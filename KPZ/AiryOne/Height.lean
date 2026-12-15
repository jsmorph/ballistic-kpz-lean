module

public import KPZ.AiryOne.Weight
public import KPZ.AiryOne.Fredholm

public section

namespace KPZ.AiryOne

open KPZDirectedLandscape MeasureTheory Filter Topology Real Reflection
noncomputable section

variable {c : ℝ} {m : ℕ}

theorem height_limit (hc : 0 < c) (h : c^3 = 2) (x y u v : ℝ) :
    Tendsto (fun n => heightPart (flat n) x y u v) atTop (𝓝 (scaledCommon c x y u v)) := by
  obtain ⟨M,C,_,hd⟩ := (integrand_bound x y (min u v)).exists
  have hb := integrable_weight.const_mul (C * exp (-M*(u+v)))
  have h₁ (n : ℕ) (z : ℝ) :
      ‖integrand n x y u v z‖ ≤ C * exp (-M*(u+v)) * exp (-|z|) := by
    rw [Real.norm_eq_abs]
    exact hd n z u v (min_le_left _ _) (min_le_right _ _)
  have hm : Measurable (reflectedPart x y u v) := by
    have hneg : Measurable (fun z : ℝ => -|z|) := by fun_prop
    have hl := measurable_free (-x) u
    have hr := measurable_free y v
    exact (((hl.comp hneg).mul hr).add (hl.mul (hr.comp hneg))).sub
      ((hl.comp hneg).mul (hr.comp hneg))
  have hi : Integrable (reflectedPart x y u v) :=
    hb.mono' hm.aestronglyMeasurable (ae_of_all _ fun z =>
      le_of_tendsto (integrand_limit x y u v z).norm (Eventually.of_forall fun n => h₁ n z))
  rw [← integral_reflected hc h x y u v hi]
  exact tendsto_integral_of_dominated_convergence _
    (fun n => (measurable_integrand n x y u v).aestronglyMeasurable)
    hb (fun n => ae_of_all _ (h₁ n)) (ae_of_all _ (integrand_limit x y u v))

theorem height_bound (x y b : ℝ) :
    ∀ᶠ M : ℝ in atTop, ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ u v : ℝ, b ≤ u → b ≤ v →
      |heightPart (flat n) x y u v| ≤ C * exp (-M*(u+v)) := by
  filter_upwards [integrand_bound x y b] with M hm
  obtain ⟨C,hC,hd⟩ := hm
  let B := ∫ z : ℝ, exp (-|z|)
  refine ⟨C * (|B|+1),by positivity,Eventually.of_forall ?_⟩
  intro n u v hu hv
  rw [← Real.norm_eq_abs]
  change ‖∫ z, integrand n x y u v z‖ ≤ _
  refine (norm_integral_le_of_norm_le (integrable_weight.const_mul (C * exp (-M*(u+v))))
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hd n z u v hu hv)).trans ?_
  rw [integral_const_mul,mul_right_comm C (|B|+1)]
  exact mul_le_mul_of_nonneg_left ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one))
    (by positivity)

theorem grid_limit (hc : 0 < c) (h : c^3 = 2) (ξ b : Fin m → ℝ) (hξ : StrictMono ξ) :
    Tendsto (fun n => mqrCdf (flat n) ⟨1,zero_lt_one⟩ ξ hξ b) atTop
      (𝓝 (cdf (fun i => ξ i/c^2) (fun i => b i/c))) :=
  cdf_limit hc (height_limit hc h) height_bound ξ b hξ

end
end KPZ.AiryOne
