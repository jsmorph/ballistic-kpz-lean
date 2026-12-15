module

public import KPZ.Sharp.Cover

@[expose] public section

namespace KPZ.Sharp

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Tests Hull Panels Lower Comparison Savings KPZ.Lattice

variable {g : Grid} {c : Setup} {X : ℤ → ℤ} {N d J P k : ℕ} {ε A : ℝ}

theorem shear_lipschitz (g : Grid) : LipschitzWith 2 (shear g) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,Real.dist_eq,shear,shear,← mul_sub,abs_mul,abs_of_pos g.speed_pos,
    NNReal.coe_ofNat]
  exact mul_le_mul_of_nonneg_right g.speed_le (abs_nonneg _)

theorem flat_arithmetic {C D F : ℝ} (_hc : 0 ≤ C) (hd : 0 ≤ D) (hf : 1 ≤ F) (ha : 0 < A)
    (h₁ : 16*C ≤ ε/2*F) (h₂ : D*((tourFactor d*8:ℕ)+1:ℝ) ≤ ε/4*A)
    (h₃ : 4*C*F+D ≤ ε/4*N) (hn : 0 < N) :
    C*(F*(4+15*(1/F^2*N))+N/F) + D*(1+(↑(tourFactor d*8*N)+1:ℝ)/A) ≤ ε*N := by
  have hF : 0 < F := zero_lt_one.trans_le hf
  have he : C*(F*(4+15*(1/F^2*N))+N/F) = 4*C*F + (16*C)*N/F := by
    field_simp
    ring
  have h₄ : 16*C*N/F ≤ ε/2*N := by
    rw [div_le_iff₀ hF]
    linarith only [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α := ℝ) N)]
  have h₅ : D*((↑(tourFactor d*8*N)+1:ℝ)/A) ≤ ε/4*N := by
    rw [← mul_div_assoc,div_le_iff₀ ha,Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) N),
      mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ N by exact_mod_cast hn) hd]
  linarith only [h₃,h₄,h₅,he]

theorem high_flat (g : Grid) (hs : Spacing J P) (d : ℕ) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), δ ≤ 1 ∧ ∀ᶠ A : ℝ in atTop, ∀ c : Setup,
      OnEvents (inputs c.Λ) (fun N ω => ∀ X, |space c (siteAt c X 0)| ≤ 4 →
        Flat g c X N (δ*N) → highSavings c P A ω (cells c X N d) ≤ ε*N) := by
  obtain ⟨C,hc,h⟩ := Savings.compression hs (Panels.radius_pos P) 1
  let F := max 1 (16*C/(ε/2))
  have hf : 1 ≤ F := le_max_left _ _
  have hf' : 0 < F := zero_lt_one.trans_le hf
  have h₁ : 16*C ≤ ε/2*F := by
    rw [mul_comm (ε/2),← div_le_iff₀ (half_pos hε)]
    exact le_max_right _ _
  obtain ⟨D,hd,hD⟩ := h F (padding d) hf (by unfold padding; positivity) 2
  refine ⟨1/F^2,by positivity,?_,?_⟩
  · rw [one_div]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hf)
  have he : 0 < ε/4 := by positivity
  filter_upwards [eventually_gt_atTop 0,
    eventually_ge_atTop (D*((tourFactor d*8:ℕ)+1:ℝ)/(ε/4))] with A ha h₂
  intro c
  let f := coords true (shear g)
  let Y := fun z => (Lattice.high A) ∘ (c.saving P (Panels.radius P) z)
  let L (N : ℕ) := tourFactor d*8*N
  let u (N : ℕ) := 4+15*(1/F^2*N)
  have hE : OnEvents (inputs c.Λ) (fun N ω =>
      swept f (padding d) 0 (u N) N 0 (L N) 1 (fun z => Y z ω) ≤ ε*N) := by
    apply OnEvents.of_ae
    · exact fun N => measurableSet_le (Savings.measurable_swept
        (Z := Y) (fun _ => (high_measurable _).comp (c.saving_measurable _ _ _)))
        measurable_const
    filter_upwards [(hD c _ (shear_lipschitz g) true 0 0 A ha).2] with ω hω
    have hl : Tendsto L atTop atTop := tendsto_atTop_mono (f := id)
      (fun _ => Nat.le_mul_of_pos_left _ (Nat.mul_pos (tourFactor_pos d) (by decide))) tendsto_id
    filter_upwards [hl.eventually hω,eventually_gt_atTop 0,
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((4*C*F+D)/(ε/4)))]
      with N hn hN h₃
    apply (hn (u N) N (by unfold u; positivity) (by positivity)).trans
    apply flat_arithmetic hc hd hf ha h₁ _ _ hN
    · rw [mul_comm (ε/4)]
      exact (div_le_iff₀ he).mp h₂
    rw [mul_comm (ε/4)]
    exact (div_le_iff₀ he).mp h₃
  apply hE.eventual_mono
  filter_upwards [eventually_ge_atTop 5] with N hn
  intro ω hω X hx hy
  rw [trace_sum]
  have ht := hy.tour (mul_le_of_le_one_left (Nat.cast_nonneg _)
    (by rw [one_div]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hf))) hx hn d
  exact le_trans (Savings.le_swept (trace_valid ht) (by rw [trace_eq]; exact hy.cover hx d)
    (fun _ => high_nonneg ha.le _)) hω

def Omissions (c : Setup) (P k : ℕ) (N : ℕ) (ω : Inputs) (X : ℤ → ℤ) (α ε : ℝ) :=
  ∀ (S : Finset ℕ) a b, Family c P ω X N k S a b → timeUsed c S a b ≤ α*N →
    negativeSum c X ω S a b ≤ ε*N

theorem omit_flat (g : Grid) (hs : Spacing J P) (hk : 0 < k)
    (C : ℕ → Setup) (U : Ultrafilter ℕ) (hε : 0 < ε) :
    ∃ δ α : ℝ, 0 < δ ∧ 0 < α ∧ ∀ᶠ n in (U:Filter ℕ), OnEvents (inputs (C n).Λ)
      (fun N ω => ∀ X, steps X → |space (C n) (siteAt (C n) X 0)| ≤ 4 →
        Flat g (C n) X N (δ*N) → Omissions (C n) P k N ω X α ε) := by
  obtain ⟨γ,hγ,h⟩ := omitted_uniform ℕ hs C U hk
    (Nat.mul_pos (tourFactor_pos (4*J)) (by decide : 0 < 8)) hε
  obtain ⟨δ,hd,h₁,hf⟩ := high_flat g hs (4*J) hγ
  obtain ⟨A,⟨α,ha,hA⟩,h₂⟩ := (h.and hf).exists
  refine ⟨δ,α,hd,ha,?_⟩
  filter_upwards [hA] with n hn
  apply (hn.and (h₂ (C n))).eventual_mono
  filter_upwards [eventually_ge_atTop 5] with N hN
  intro ω hω X hx hx₀ hy
  have ht := hy.tour (mul_le_of_le_one_left (Nat.cast_nonneg _) h₁) hx₀ hN (4*J)
  exact hω.1 X hx ht (hω.2 X hx₀ hy)

end
end KPZ.Sharp
