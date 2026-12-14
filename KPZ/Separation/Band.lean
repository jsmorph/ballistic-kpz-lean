module

public import KPZ.Separation.Widths
public import KPZ.Road.Basic

@[expose] public section

namespace KPZ.Separation

open Real Filter Topology Road
noncomputable section

variable {Λ i n M : ℕ} {δ f x : ℝ} {w : ℕ → ℝ}

structure Spacing (δ : ℝ) : Prop where
  pos : 0 < δ
  small : δ ≤ 1/1000

def center (δ : ℝ) (w : ℕ → ℝ) (i : ℕ) :=
  (if (1+δ)*w (i+1) < w i then 1-5*δ/2 else 1-3*δ) * w (i+1)

def Band (δ : ℝ) (w : ℕ → ℝ) (i : ℕ) (x : ℝ) :=
  |x - center δ w i| ≤ δ/10 * w (i+1)

theorem center_bounds (h : Widths Λ f w) (hδ : Spacing δ) (i : ℕ) :
    (1-3*δ)*w (i+1) ≤ center δ w i ∧ center δ w i ≤ (1-5*δ/2)*w (i+1) := by
  have hp := mul_pos hδ.pos (h.pos (i+1))
  unfold center
  split <;> constructor <;> linarith

theorem center_fits (h : Widths Λ f w) (hδ : Spacing δ) (i : ℕ) :
    w (i+1)/2 ≤ center δ w i ∧ center δ w i ≤ w (i+1) := by
  obtain ⟨hl,hu⟩ := center_bounds h hδ i
  have hl' := mul_le_mul_of_nonneg_right hδ.small (h.pos (i+1)).le
  have hp := mul_pos hδ.pos (h.pos (i+1))
  constructor <;> linarith [h.pos (i+1)]

theorem Band.bounds (hx : Band δ w i x) (h : Widths Λ f w) (hδ : Spacing δ) :
    (1-4*δ)*w (i+1) ≤ x ∧ x ≤ (1-2*δ)*w (i+1) := by
  have hp := mul_pos hδ.pos (h.pos (i+1))
  obtain ⟨hl,hu⟩ := center_bounds h hδ i
  obtain ⟨ha,hb⟩ := abs_le.mp hx
  constructor <;> linarith

theorem Band.fits (hx : Band δ w i x) (h : Widths Λ f w) (hδ : Spacing δ) :
    9/10*w (i+1) ≤ x ∧ x ≤ w (i+1) := by
  obtain ⟨hl,hu⟩ := hx.bounds h hδ
  have h₁ := mul_le_mul_of_nonneg_right hδ.small (h.pos (i+1)).le
  have hp := mul_pos hδ.pos (h.pos (i+1))
  constructor <;> linarith [h.pos (i+1)]

theorem Band.expanded (hx : Band δ w i x) (h : Widths Λ f w) (hδ : Spacing δ) :
    w (i+1) ≤ (1+5*δ)*x ∧ (1+5*δ)*x ≤ 1 := by
  obtain ⟨hl,hu⟩ := hx.fits h hδ
  constructor
  · have hm := mul_le_mul_of_nonneg_left hl hδ.pos.le
    linarith [(hx.bounds h hδ).1,mul_pos hδ.pos (h.pos (i+1))]
  have hm := mul_le_mul_of_nonneg_left (hu.trans (h.upper _)) hδ.pos.le
  linarith [h.upper (i+1),hδ.small]

theorem Band.sharp (hx : Band δ w i x) (h : Widths Λ f w) (hδ : Spacing δ)
    (hs : Sharp δ w i) :
    x ≤ w (i+2) ∧ w i ≤ (1+100*δ)*x := by
  have he := mul_le_mul_of_nonneg_left (h.anti (Nat.le_succ (i+1))) hδ.pos.le
  have h₁ := mul_le_mul_of_nonneg_left (hx.fits h hδ).1 hδ.pos.le
  obtain ⟨hl,hu⟩ := hx.bounds h hδ
  have hp := mul_pos hδ.pos (h.pos (i+1))
  constructor <;> linarith [hs.1,hs.2]

theorem rounded_band (h : Widths Λ f w) (hδ : Spacing δ) (hm : 0 < M)
    (hn : 0 < n) (ht : M ∣ n) (hi : 10*M ≤ δ*w (i+1)*n) :
    ∃ x, Admissible M n x ∧ Band δ w i x ∧ x ≤ center δ w i := by
  have he := center_fits h hδ i
  have hl := mul_le_mul_of_nonneg_right hδ.small
    (mul_nonneg (h.pos (i+1)).le (Nat.cast_nonneg (α := ℝ) n))
  have hg : (M:ℝ) ≤ n * center δ w i := by
    linarith [mul_le_mul_of_nonneg_left he.1 (Nat.cast_nonneg (α := ℝ) n),
      mul_nonneg (h.pos (i+1)).le (Nat.cast_nonneg (α := ℝ) n)]
  obtain ⟨x,hx,hu,hb⟩ := Admissible.round_down hm hn ht hg (he.2.trans (h.upper _))
  refine ⟨x,hx,?_,hu⟩
  rw [Band,abs_of_nonpos (sub_nonpos.mpr hu)]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hn)
  linarith


theorem Band.exceptional (hx : Band δ w i x) (h : Widths Λ f w) (hδ : Spacing δ)
    (he : ¬Sharp δ w i) :
    f/2*x ≤ center δ w (i+1) ∧ center δ w (i+1) ≤ (1-δ/100)*x := by
  have hc := center_fits h hδ (i+1)
  have hm := mul_le_mul_of_nonneg_left (hx.fits h hδ).2 hδ.pos.le
  constructor
  · linarith [h.ratio (i+1),mul_le_mul_of_nonneg_left (hx.fits h hδ).2 h.factor.le]
  have h₁ := (abs_le.mp hx).1
  have hp := mul_pos hδ.pos (h.pos (i+1))
  by_cases hd : (1+δ)*w (i+2) < w (i+1)
  · have h₂ : 1-5*δ/2 ≤ (1-17*δ/5)*(1+δ) := by
      nlinarith [hδ.pos,hδ.small,mul_le_mul_of_nonneg_left hδ.small hδ.pos.le]
    have h₃ := mul_le_mul_of_nonneg_right h₂ (h.pos (i+2)).le
    have h₄ := mul_le_mul_of_nonneg_left hd.le (by linarith [hδ.small] : 0 ≤ 1-17*δ/5)
    linarith [(center_bounds h hδ i).1,(center_bounds h hδ (i+1)).2]
  have hd' : (1+δ)*w (i+1) < w i :=
    lt_of_not_ge fun hle => he ⟨hle,le_of_not_gt hd⟩
  rw [center,ite_eq_left hd'] at h₁
  rw [center,ite_eq_right hd]
  linarith [mul_le_mul_of_nonneg_left (h.anti (Nat.le_succ (i+1)))
    (by linarith [hδ.small] : 0 ≤ 1-3*δ)]

theorem Band.transfer (hx : Band δ w i x) (h : Widths Λ f w) (hδ : Spacing δ)
    (hs : Sharp δ w i) (hm : 0 < M) (hn : 0 < n) (ht : M ∣ n)
    (hi : 10*M ≤ δ*w (i+2)*n) (ha : Admissible M n x) :
    ∃ y, Admissible M n y ∧ Band δ w (i+1) y ∧
      (x/2 ≤ y ∧ y ≤ (1-δ/100)*x ∨ y = x) := by
  by_cases he : Band δ w (i+1) x
  · exact ⟨x,ha,he,Or.inr rfl⟩
  obtain ⟨y,hy,hb,hu⟩ := rounded_band h hδ hm hn ht hi
  refine ⟨y,hy,hb,Or.inl ⟨?_,?_⟩⟩
  · linarith [(hx.sharp h hδ hs).1,(hb.fits h hδ).1,h.pos (i+2)]
  have h₁ := (abs_le.mp hx).1
  rw [center,ite_eq_right (not_lt.mpr hs.1)] at h₁
  have hl : -(δ/10*w (i+2)) ≤ x - center δ w (i+1) := by
    rw [center,ite_eq_right (not_lt.mpr hs.2)]
    linarith [mul_le_mul_of_nonneg_left (h.anti (Nat.le_succ (i+1)))
      (by linarith [hδ.small] : 0 ≤ 1-3*δ-δ/10)]
  have hr : δ/10*w (i+2) < x - center δ w (i+1) :=
    lt_of_not_ge fun hh => he (abs_le.mpr ⟨hl,hh⟩)
  linarith [mul_le_mul_of_nonneg_left (hx.sharp h hδ hs).1 hδ.pos.le,
    mul_pos hδ.pos (h.pos (i+2))]

end
end KPZ.Separation
