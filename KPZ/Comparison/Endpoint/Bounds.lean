module

public import KPZ.Comparison.Endpoint.Accuracy

@[expose] public section

namespace KPZ.Comparison.Endpoint

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals

variable {b : Bool} {M T t u : ℝ≥0} {x y z : ℤ} {ω η ξ : Slice}
  {A C D H P α c E F G a p q δ r : ℝ}

structure Bounds (b : Bool) (t : ℝ≥0) (c α E : ℝ) (ω : Slice) : Prop where
  precise : Precise b t α E ω
  lower : ∀ y, reaches b ω 0 y →
    direction t y ≤ 1 ∧ lowerFactor c * radialCost t y ≤ cost b t ω 0 y + E

theorem Bounds.mono (h : Bounds b t c α E ω) (he : E ≤ F) : Bounds b t c α F ω where
  precise x y hx hy hxy :=
    ⟨(h.precise x y hx hy hxy).1,(h.precise x y hx hy hxy).2.trans (add_le_add le_rfl he)⟩
  lower y hy := ⟨(h.lower y hy).1,(h.lower y hy).2.trans (add_le_add le_rfl he)⟩

theorem bounds_of_precise (ht : 0 < t) (hc : 0 < c) (hα : α ≤ 1/2) (hE : 0 ≤ E)
    (h : Precise b t α E ω) (hf : FarLower t c ω)
    (hr : Raw b 0 (maxSpeed*t) ω) : Bounds b t c α E ω := by
  refine ⟨h,?_⟩
  intro y hy
  have hp := NNReal.coe_pos.mpr ht
  have hv : |(y:ℝ)| ≤ maxSpeed*t := by simpa using hr.travel hy
  have h₀ := direction_nonneg t y
  have h₁ : direction t y ≤ 1 := (div_le_one (mul_pos maxSpeed_pos hp)).mpr hv
  refine ⟨h₁,?_⟩
  rcases le_or_gt |(y : ℝ)| ((t : ℝ)/4) with hz|hz
  · have hv' : direction t y ≤ |(y : ℝ)/t| := by
      rw [direction,abs_div,abs_of_pos hp]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hp (le_mul_of_one_le_left hp.le maxSpeed_one)
    have hm : |(y : ℝ)/t| ≤ 1 := by rw [abs_div,abs_of_pos hp,div_le_one hp]; linarith
    have h₂ : radialCost t y ≤ shapeCost t 0 y := by
      have he := loss_increase h₀ hv' hm
      rw [loss_abs] at he
      rw [shapeCost,Int.cast_zero,sub_zero]
      exact mul_le_mul_of_nonneg_left he hp.le
    have h₃ := (abs_le.mp (h.origin (y := y) (by linarith)).2).1
    have h₄ := radial_nonneg h₁
    linarith only [h₂,h₃,mul_le_mul_of_nonneg_right (show lowerFactor c ≤ 1/2 from min_le_left _ _) h₄,
      mul_le_mul_of_nonneg_right hα (h₄.trans h₂)]
  · have h₂ : 4*c*t ≤ cost b t ω 0 y := by
      cases b
      · exact (hf 0 y (by simpa using (mul_pos maxSpeed_pos hp).le)).2 (by simpa using hz)
      · exact (hf y 0 hv).2 (by simpa using hz)
    have h₃ := loss_upper (by rwa [abs_of_nonneg h₀] : |direction t y| ≤ 1)
    have h₄ := (le_div_iff₀ speed_pos).mp (show lowerFactor c ≤ 4*c/speed from min_le_right _ _)
    unfold radialCost
    linarith only [h₂,hE,mul_le_mul_of_nonneg_right h₄ hp.le,
      mul_le_mul_of_nonneg_left h₃ (mul_pos (lowerFactor_pos hc) hp).le]

def Uniform (c : ℝ) :=
  ∀ α : ℝ, 0 < α → α ≤ 1/2 →
    ∃ C p δ : ℝ, 0 < C ∧ 0 < p ∧ 0 < δ ∧ ∀ᶠ t : ℝ≥0 in atTop,
      ∀ r : ℝ, 1 ≤ r → r ≤ (t : ℝ)^δ → ∀ b : Bool,
        Except (clocks t) (C*exp (-r)) (Bounds b t c α (slabError C p r t))

theorem uniform (ha : AngularContraction) (hc : CenteredTail) (hg : BetaGrowth) :
    ∃ c : ℝ, 0 < c ∧ Uniform c := by
  obtain ⟨c,hc₀,h⟩ := slab_bounds ha hc hg
  obtain ⟨D,hD,hd⟩ := (((hc.near ha (near_mean ha hc hg)).fan hg).window hg).doubling
  refine ⟨c,hc₀,?_⟩
  intro α hα hα'
  let a := α/(1+D)
  have ha₀ : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1/2 := (div_le_self hα.le (by linarith : 1 ≤ 1+D)).trans hα'
  have ha'' : a*(1+D) ≤ α := (div_mul_cancel₀ _ (by positivity : 1+D ≠ 0)).le
  obtain ⟨C,p,d,hC,hp,hδ,h⟩ := h a ha₀ ha'
  let H := C+3*exp 1
  have hH : C ≤ H := le_add_of_nonneg_right (by positivity)
  refine ⟨H,p,min d 1,hC.trans_le hH,hp,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with t h ht r hr hr' b
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have ht₀ := zero_lt_one.trans_le ht
  have h₁ := hr'.trans (rpow_le_rpow_of_exponent_le ht' (min_le_left _ _))
  have h₂ : r ≤ (t:ℝ) := by
    simpa using hr'.trans (rpow_le_rpow_of_exponent_le ht' (min_le_right _ _))
  have h₃ : Except (clocks t) (C*exp (-r)) (Slab t c a (slabError C p r t)) := h r hr h₁
  have h₄ := (raw b 0 (t:ℝ) t).mono (mul_le_mul_of_nonneg_left (exp_monotone (neg_le_neg h₂))
    (by positivity : 0 ≤ 3*exp 1))
  rw [show 3*exp 1*t+t = maxSpeed*t by unfold maxSpeed; ring] at h₄
  rw [show H*exp (-r) = C*exp (-r)+3*exp 1*exp (-r) by unfold H; ring]
  apply (h₃.and h₄).imp
  rintro ω ⟨⟨_,hf,hh⟩,hw⟩
  have hr₀ := zero_lt_one.trans_le hr
  have he : 0 ≤ slabError C p r t := by unfold slabError; have := beta_pos t; positivity
  exact (bounds_of_precise ht₀ hc₀ hα' he (precise hh hd hD ht₀ ha₀ ha'' b) hf hw).mono
    (larger_error t hC hH le_rfl hr)

end
end KPZ.Comparison.Endpoint
