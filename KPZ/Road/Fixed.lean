module

public import KPZ.Road.Assemble

@[expose] public section

namespace KPZ.Road

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty

variable {Λ M n m : ℕ} {s w w₀ ε u : ℝ}

theorem shape_inner (hΛ : 0 < Λ) (hw : w ≤ 1) (hu : |u| ≤ w) :
    Penalty.shape Λ w ≤ Penalty.shape Λ u := by
  have hp : 0 ≤ w := (abs_nonneg u).trans hu
  have hl : |w| ≤ (Λ:ℝ)^10 := by
    rw [abs_of_nonneg hp]
    exact hw.trans (one_le_pow₀ (by exact_mod_cast hΛ))
  have hh := (shape_concave hΛ).min_le_of_mem_Icc
    (abs_le.mp (by rw [abs_neg]; exact hl : |-w| ≤ (Λ:ℝ)^10)) (abs_le.mp hl) (abs_le.mp hu)
  rwa [Penalty.shape_even,min_self] at hh

theorem fixed_mean (hΛ : 0 < Λ) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ (w : ℝ), w ≤ 199/200 → ∀ x : ℤ, |(x:ℝ)| ≤ w*m →
      m*(Penalty.shape Λ w-ε) ≤ Penalty.mean Λ (m*Λ^10) x := by
  have hq : (199:ℝ)/200 < (Λ:ℝ)^10 :=
    lt_of_lt_of_le (by norm_num : (199:ℝ)/200 < 1) (one_le_pow₀ (by exact_mod_cast hΛ))
  have ht : Tendsto (fun m : ℕ => m*Λ^10) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_right i (by positivity)) tendsto_id
  filter_upwards [eventually_gt_atTop 0,ht.eventually (mean_uniform hΛ hq he)]
    with m hm h w hw x hx
  simp only [time_layers hΛ] at h
  have hp : 0 < (m:ℝ) := by positivity
  have hu : |(x:ℝ)/m| ≤ w := by rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]; exact hx
  have hf := h x (hx.trans (mul_le_mul_of_nonneg_right hw hp.le))
  rw [mul_comm,← le_div_iff₀ hp]
  linarith [(abs_le.mp hf).1,shape_inner hΛ (show w ≤ 1 by linarith) hu]

theorem price_fixed (hΛ : 0 < Λ) (hs : Parameters s M) (hw : 0 < w₀) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ w, Admissible M n w → w₀ ≤ w →
      price Λ s n w ≤ n*(1+s)*Penalty.deficit Λ w + ε*n := by
  have hp := hs.positive
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  obtain ⟨D,hD⟩ := eventually_atTop.mp (fixed_mean hΛ (half_pos he))
  obtain ⟨r,hr,hd,hd'⟩ := ((eventually_ge_atTop D).and ((eventually_gt_atTop 0).and
    (ht.eventually (eventually_ge_atTop (1/(w₀*s)))))).exists
  let C := (2*(r:ℝ)*Λ^10+1+2*r)*1000
  filter_upwards [eventually_ge_atTop r,ht.eventually (eventually_ge_atTop (C/(w₀*s)))]
    with n hn hu w ha hw'
  have hds : 1 ≤ w*s*r := by
    have hh := (div_le_iff₀ (by positivity : 0 < w₀*s)).mp hd'
    rw [mul_comm] at hh
    exact hh.trans (mul_le_mul (mul_le_mul_of_nonneg_right hw' hp.le)
      le_rfl (by positivity) (mul_pos ha.positive hp).le)
  apply price_of_boxes hΛ hs ha he hd hn hds
  intro m hm hm'
  refine ⟨m*Λ^10,Nat.le_mul_of_pos_right _ (by positivity),?_,?_⟩
  · have hu' := (div_le_iff₀ (by positivity : 0 < w₀*s)).mp hu
    have hh : (m:ℝ) ≤ 2*r := by exact_mod_cast hm'
    rw [Nat.cast_mul,Nat.cast_pow]
    unfold C at hu'
    linarith [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (Λ:ℝ)^10),
      mul_le_mul_of_nonneg_right hw' (by positivity : 0 ≤ (n:ℝ)*s)]
  · intro x hx
    rw [bridgeMean_full Λ le_rfl]
    exact hD m (hr.trans hm) w ha.upper x hx

end
end KPZ.Road
