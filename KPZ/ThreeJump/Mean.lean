module

public import KPZ.ThreeJump.Cycle

@[expose] public section

namespace KPZ.ThreeJump

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Jump
noncomputable section

variable {σ : LineLaw} {ν : FieldLaw} {τ : Time}
  {a b c p q r s x y z u R A B C K : ℝ} {w : Pair}

open Set Parabola

def average (σ : LineLaw) (ν : FieldLaw) (τ : Time) (p q : ℝ) :=
  ∫ w, gain τ (kink p q 0) 0 w ∂(σ.prod ν : Measure Pair)

theorem gain_integrable (h : Normalized σ ν) (τ : Time) (p q : ℝ) :
    Integrable (gain τ (kink p q 0) 0) (σ.prod ν : Measure Pair) := by
  let L := (max |p| |q|).toNNReal
  have hp : |p| ≤ L := (le_max_left _ _).trans (le_coe_toNNReal _)
  have hq : |q| ≤ L := (le_max_right _ _).trans (le_coe_toNNReal _)
  obtain ⟨_,_,hn⟩ := normalized_norms h.bounds (L+L) ⟨τ.val,τ.property.le⟩
    (q := 1) le_rfl (by norm_num)
  exact (hn τ le_rfl 0 _ (kink_lip hp hq _)).finite.integrable le_rfl

theorem convex_average (h : Normalized σ ν) (τ : Time) :
    ConvexOn ℝ univ (fun u : ℝ × ℝ => average σ ν τ u.1 u.2) := by
  refine ⟨convex_univ,?_⟩
  rintro ⟨p,q⟩ _ ⟨r,s⟩ _ a b ha hb he
  change average σ ν τ (a*p+b*r) (a*q+b*s) ≤ a*average σ ν τ p q + b*average σ ν τ r s
  have hi := gain_integrable h τ
  unfold average
  rw [← integral_const_mul,← integral_const_mul,← integral_add
    ((hi p q).const_mul _) ((hi r s).const_mul _)]
  apply integral_mono_ae (hi _ _) (((hi p q).const_mul _).add ((hi r s).const_mul _))
  filter_upwards [Bracket.stable h τ] with w hw
  have hm (u v : ℝ) := formula (kink_localized hw u v 0) (kink_center _ _ _)
  obtain ⟨z,hz⟩ := (hm (a*p+b*r) (a*q+b*s)).1
  have h₁ := mul_le_mul_of_nonneg_left ((hm p q).2 (mem_range_self z)) ha
  have h₂ := mul_le_mul_of_nonneg_left ((hm r s).2 (mem_range_self z)) hb
  have hv : (a+b)*payoff τ w z = 1*payoff τ w z := by rw [he]
  simp only [Pi.add_apply,kink,ContinuousMap.coe_mk] at hz h₁ h₂ ⊢
  linarith only [hz,h₁,h₂,hv]

theorem continuous_average (h : Normalized σ ν) (τ : Time) :
    Continuous (fun u : ℝ × ℝ => average σ ν τ u.1 u.2) :=
  continuousOn_univ.mp ((convex_average h τ).continuousOn isOpen_univ)

theorem average_self (h : Normalized σ ν) (τ : Time) (p : ℝ) :
    average σ ν τ p p = τ.val*(p^2/4) := by
  have he : kink p p 0 = linearDrift p := by
    ext x
    rcases le_total x 0 with hx|hx
    · simp [kink_left p p hx]
    simp [kink_right p p hx]
  rw [average,he]
  exact h.current τ p

theorem average_le_log (h : Normalized σ ν) (hs : Spatial.OutputBound σ ν)
    (ha : Flat.Adjoint σ ν) (τ : Time) (p q : ℝ) :
    (p-q)/2 * average σ ν τ p q ≤ log (moment σ ν τ p q) := by
  have hx := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (ae_of_all _ fun _ => mem_univ _) ((gain_integrable h τ p q).const_mul ((p-q)/2))
    (moment_integrable h hs ha τ p q)
  rw [integral_const_mul] at hx
  exact (Real.le_log_iff_exp_le (moment_pos h hs ha τ p q)).mpr hx

end
end KPZ.ThreeJump
