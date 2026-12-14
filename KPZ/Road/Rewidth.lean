module

public import KPZ.Road.Narrow

@[expose] public section

namespace KPZ.Road

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty

variable {Λ M n L b k : ℕ} {s h w u : ℝ}

theorem frame_slope_pos (hΛ : 0 < Λ) (hs : Parameters s M) (ha : Admissible M n w) :
    0 < (frame Λ s n w).slope := by
  have hw := ha.positive
  have h₁ : 0 < 1-s := by linarith [hs.small]
  have h₂ := hs.positive
  have ht := tau_real_pos hΛ
  unfold frame
  dsimp
  positivity

theorem frame_scales (Λ : ℕ) (hs : Parameters s M) (ha : Admissible M n w)
    (hf : 1000/s ≤ n*w) :
    let f := frame Λ s n w
    1 ≤ f.radius ∧ 2*f.radius ≤ f.drift ∧ f.space/2 ≤ f.drift ∧ (f.drift:ℝ) ≤ f.space := by
  rw [div_le_iff₀ hs.positive] at hf
  have hp := mul_pos ((Nat.cast_pos (α := ℝ)).mpr ha.length) ha.positive
  have hm := mul_le_mul_of_nonneg_left hs.small.le hp.le
  dsimp only
  rw [frame_drift Λ hs ha]
  simp only [frame]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith [mul_pos hp hs.positive]

theorem frame_narrow (hΛ : 0 < Λ) (hs : Parameters s M) (ha : Admissible M n w)
    (ha' : Admissible M (L*n) u) (hf : 1000/s ≤ n*w)
    (hlo : w/2 ≤ u) (hhi : u ≤ (1-h)*w) (hh : 0 < h)
    (hk : 0 < k) (hkh : 4 ≤ k*h) (hl : 4*k ≤ L) (hls : 10000*k ≤ L*s) :
    Narrow (frame Λ s n w) (frame Λ s (L*n) u) k := by
  let f := frame Λ s n w
  let g := frame Λ s (L*n) u
  have hr := frame_scales Λ hs ha hf
  have hp := hs.positive
  have hw := ha.positive
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr ha.length
  have h₁ := frame_slope_pos hΛ hs ha
  have h₂ := frame_slope_pos hΛ hs ha'
  have h₃ : g.slope ≤ (1-h)*f.slope := by
    have h₄ : 0 < (1-s)/(1+s)*(tau Λ:ℝ) := by
      have hs' : 0 < 1-s := by linarith [hs.small]
      have := tau_real_pos hΛ
      positivity
    simp only [f,g,frame]
    simpa only [mul_div_assoc,mul_assoc] using mul_le_mul_of_nonneg_right hhi h₄.le
  have h₅ : g.slope ≤ f.slope := h₃.trans (mul_le_of_le_one_left h₁.le (by linarith))
  have hD : 0 ≤ (f.drift:ℝ) := by linarith [hr.1,hr.2.1]
  have he : f.slope*↑(k*f.layers) = k*f.drift := by
    rw [Nat.cast_mul,mul_left_comm,frame_winds hΛ hs ha]
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hl' : 4*(k:ℝ) ≤ L := by exact_mod_cast hl
  have hR : (k:ℝ)*f.space ≤ g.space/2 := by
    simp only [f,g,frame,Nat.cast_mul]
    linarith [mul_le_mul_of_nonneg_right hl' (mul_pos hn hw).le,
      mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ (L:ℝ)*n)]
  have hF : f.space ≤ k*f.space :=
    le_mul_of_one_le_left (mul_pos hn hw).le hk'
  have hS : f.radius ≤ k*f.space := by
    apply le_trans _ hF
    simp only [f,frame]
    linarith [mul_le_mul_of_nonneg_left hs.small.le (mul_pos hn hw).le,mul_pos hn hw]
  have hL : 5*k*f.space ≤ g.radius := by
    simp only [f,g,frame,Nat.cast_mul]
    linarith [mul_le_mul_of_nonneg_right hls (mul_pos hn hw).le,
      mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ (L:ℝ)*n*s)]
  have hK := mul_le_mul_of_nonneg_left hr.2.2.2 (Nat.cast_nonneg (α := ℝ) k)
  refine ⟨hr.1,hr.2.1,frame_winds hΛ hs ha,⟨h₂.le,h₅⟩,?_,?_,?_,?_⟩
  · apply (mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg (k*f.layers))).trans
    rw [mul_assoc,he]
    linarith [mul_le_mul_of_nonneg_right hkh hD]
  · simp only [frame,Nat.cast_mul,mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  · linarith
  · linarith [show 0 < f.space from mul_pos hn hw]

theorem price_narrow (hΛ : 0 < Λ) (hs : Parameters s M) (ha : Admissible M n w)
    (ha' : Admissible M (b*k*n) u) (hf : 1000/s ≤ n*w)
    (hb : 0 < b) (hk : 0 < k) (ht : Narrow (frame Λ s n w) (frame Λ s (b*k*n) u) k) :
    price Λ s (b*k*n) u ≤ (3*(b*k:ℕ):ℝ)*price Λ s n w := by
  have hp : 0 < (3*(b*k:ℕ):ℝ) := by positivity
  rw [mul_comm (3*(b*k:ℕ):ℝ),← div_le_iff₀ hp]
  apply le_price hΛ hs ha hf
  intro r
  rw [div_le_iff₀ hp]
  have h := Span.multiple (ht.span r hΛ) hb 0
  have hl : b*(k*(frame Λ s n w).layers) = (frame Λ s (b*k*n) u).layers := by
    rw [← Nat.mul_assoc,← Nat.cast_inj (R := ℝ),Nat.cast_mul,frame_layers Λ hs ha,
      frame_layers Λ hs ha']
    push_cast
    ring
  rw [hl] at h
  apply (h.price hΛ hs ha' (r.anchorSite_period (frame_winds hΛ hs ha'))).trans
  exact le_of_eq (by push_cast; ring)

theorem price_rewidth (hs : Parameters s M) (hh : 0 < h) (_hh' : h < 1/4) :
    ∃ L : ℕ, ∃ C K : ℝ, 2 ≤ L ∧ (L:ℝ) ≤ C ∧ ∀ Λ : ℕ, 0 < Λ → ∀ n w u,
      Admissible M n w → Admissible M (L*n) u → K ≤ n*w →
      (w/2 ≤ u ∧ u ≤ (1-h)*w ∨ u=w) →
      price Λ s (L*n) u ≤ C*price Λ s n w := by
  obtain ⟨k,hk⟩ := exists_nat_gt (4/h)
  obtain ⟨b,hb⟩ := exists_nat_gt (10000/s)
  have hp := hs.positive
  have hk' : 0 < k := Nat.cast_pos (α := ℝ) |>.mp (lt_trans (by positivity) hk)
  have hb' : 4 ≤ b := by
    rw [← Nat.cast_le (α := ℝ)]
    push_cast
    exact ((le_div_iff₀ hp).mpr (by linarith [hs.small])).trans hb.le
  have hl : 4*k ≤ b*k := Nat.mul_le_mul_right k hb'
  have hls : 10000*k ≤ (↑(b*k):ℝ)*s := by
    rw [Nat.cast_mul,mul_right_comm]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mp hb.le) (Nat.cast_nonneg k)
  refine ⟨b*k,3*(b*k:ℕ),1000/s,by omega,by linarith [Nat.cast_nonneg (α := ℝ) (b*k)],?_⟩
  intro Λ hΛ n w u ha ha' hf hu
  rcases hu with ⟨hlo,hhi⟩|rfl
  · exact price_narrow hΛ hs ha ha' hf (by omega) hk'
      (frame_narrow hΛ hs ha ha' hf hlo hhi hh hk' ((div_le_iff₀ hh).mp hk.le) hl hls)
  · apply (price_group hΛ hs ha hf (k := b*k) (by omega)).trans
    exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) (b*k)])
      (price_nonneg hΛ _ _ _)

end
end KPZ.Road
