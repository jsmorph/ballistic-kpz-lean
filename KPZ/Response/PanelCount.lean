module

public import KPZ.Response.ChainTail

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Calibration
open scoped ENNReal

namespace Usable

variable {n : ℕ} {t : ℝ≥0} {K r : ℝ}

def Good (t : ℝ≥0) (D : ℝ) (x y : ℤ) (k : ℕ) : Prop :=
  |(y:ℝ)-x| ≤ D * cellSize t ∧ (k:ℝ) ≤ speed*t + D*beta t

def cap (r K : ℝ) := max (4*K+2) ((8*K+4)^(1/r:ℝ)+1)

theorem cap_pos (r : ℝ) (hK : 0 < K) : 0 < cap r K :=
  lt_max_of_lt_left (by positivity)

theorem movement (ht : 0 < t) (x y : ℤ) :
    |(y:ℝ)-x| ≤ (|((index t y - index t x : ℤ):ℝ)|+1) * cellSize t := by
  have h (a : ℤ) : (index t a:ℝ) * cellSize t ≤ a ∧
      (a:ℝ) < (index t a:ℝ) * cellSize t + cellSize t := by
    have hh : a ∈ cell (cellSize t) (index t a) := mem_cell (cellSize_pos ht) _
    rw [cell,Finset.mem_Ico] at hh
    exact_mod_cast hh
  have hh := abs_le.mp (le_refl |((index t y - index t x : ℤ):ℝ)|)
  push_cast at hh ⊢
  have hx := h x
  have hy := h y
  rw [abs_le]
  constructor <;> linarith only [hx,hy,mul_le_mul_of_nonneg_right hh.1
    (Nat.cast_nonneg (α := ℝ) (cellSize t)),mul_le_mul_of_nonneg_right hh.2
    (Nat.cast_nonneg (α := ℝ) (cellSize t))]

def fee (t : ℝ≥0) (r : ℝ) (x y : ℤ) (k : ℕ) :=
  max (gain t k) 0 / 2 + |((index t y - index t x : ℤ):ℝ)|^r / 4

theorem fee_nonneg (t : ℝ≥0) (r : ℝ) (x y : ℤ) (k : ℕ) : 0 ≤ fee t r x y k := by
  unfold fee
  positivity

theorem affordable (ht : 0 < t) (hr : 0 < r) {x y : ℤ} {k : ℕ}
    (h : fee t r x y k ≤ 2*K+1) : Good t (cap r K) x y k := by
  let a := |((index t y - index t x : ℤ):ℝ)|
  have ha : 0 ≤ a := abs_nonneg _
  change max (gain t k) 0 / 2 + a^r / 4 ≤ 2*K+1 at h
  constructor
  · have hh : a^r ≤ 8*K+4 := by linarith only [h,le_max_right (gain t k) 0]
    have he := rpow_le_rpow (rpow_nonneg ha _) hh (by positivity : 0 ≤ 1/r)
    rw [one_div,rpow_rpow_inv ha hr.ne'] at he
    apply (movement ht x y).trans
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    exact (add_le_add_left he 1).trans (by simp [cap,one_div])
  · have hh : gain t k ≤ 4*K+2 := by
      linarith only [h,le_max_left (gain t k) 0,rpow_nonneg ha r]
    linarith only [(div_le_iff₀ (beta_pos _)).mp (hh.trans
      (show 4*K+2 ≤ cap r K from le_max_left _ _))]

private theorem many_small (f : Fin n → ℝ) (hf : ∀ i, 0 ≤ f i) (hK : 0 < K)
    (hs : (∑ i, f i) ≤ (K+1/2)*n) :
    ∃ S : Finset (Fin n), n ≤ 2*S.card ∧ ∀ i ∈ S, f i ≤ 2*K+1 := by
  let P (i : Fin n) := f i ≤ 2*K+1
  classical
  let S := Finset.univ.filter P
  let T := Finset.univ.filter (fun i => ¬ P i)
  have he : S.card + T.card = n := by
    simpa [S,T] using Finset.card_filter_add_card_filter_not (s := Finset.univ) P
  have h₁ : (T.card:ℝ) * (2*K+1) ≤ (K+1/2)*n := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    exact (Finset.sum_le_sum (s := T) (fun i hi => (lt_of_not_ge
      (Finset.mem_filter.mp hi).2).le)).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
        (fun i _ _ => hf i)).trans hs)
  have h₂ : 2*T.card ≤ n := by
    have h₃ : (2:ℝ)*T.card ≤ n := by
      apply le_of_mul_le_mul_left _ (show 0 < K+1/2 by positivity)
      linarith only [h₁]
    exact_mod_cast h₃
  exact ⟨S,by omega,fun _ hi => (Finset.mem_filter.mp hi).2⟩

def Many (t : ℝ≥0) (D : ℝ) (a : ℤ) (ω : Layers n) : Prop :=
  ∀ x : Chain n, ∀ k : Fin n → ℕ, index t (x 0) = a → Segments x k ω →
    (n:ℝ) * (speed*t - beta t) ≤ ∑ i, (k i:ℝ) →
    ∃ S : Finset (Fin n), n ≤ 2*S.card ∧ ∀ i ∈ S, Good t D (x i.castSucc) (x i.succ) (k i)

theorem many_of_charge (ht : 0 < t) (hK : 0 < K) (hr : 0 < r)
    {a : ℤ} {ω : Layers n} (h : ω ∉ exceeds n t r K a) :
    Many t (cap r K) a ω := by
  intro x k ha hx hs
  let f (i : Fin n) := fee t r (x i.castSucc) (x i.succ) (k i)
  have hu : (∑ i, charge t r (jumps (index t ∘ x) i) (k i)) < K*n :=
    lt_of_not_ge fun he => h ⟨x,k,ha,hx,he⟩
  have hg : -(n:ℝ) ≤ ∑ i, gain t (k i) := by
    simp only [gain,← Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [le_div_iff₀ (beta_pos _)]
    linarith only [hs]
  have he (i : Fin n) : charge t r (jumps (index t ∘ x) i) (k i) = gain t (k i) / 2 + f i :=
    add_assoc ..
  simp_rw [he,Finset.sum_add_distrib,← Finset.sum_div] at hu
  obtain ⟨S,hS,hf⟩ := many_small f (fun _ => fee_nonneg _ _ _ _ _) hK (by linarith only [hu,hg])
  exact ⟨S,hS,fun i hi => affordable ht hr (hf i hi)⟩

/-- At least half the panels have both bounded displacement and bounded
saving on every path scoring within one fluctuation unit per panel.
The probability bound is for a whole starting cell. -/
theorem usable_panels (hg : BetaGrowth) (hk : LocalKernel 0.99) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ a : ℤ, ∀ n : ℕ,
      (layers t n).real {ω | ¬Many t D a ω} ≤ exp (-(n:ℝ)) := by
  obtain ⟨r,C,hr,hC,h⟩ := transfer hg hk
  have hK := rate_pos r hC
  refine ⟨cap r (rate r C),cap_pos r hK,?_⟩
  filter_upwards [eventually_gt_atTop 0,h] with t ht h a n
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (h.tail ht hr hC a n)
  intro ω hω
  exact by_contra fun he => hω (many_of_charge ht hK hr he)

end Usable

end Response

end
end KPZ
