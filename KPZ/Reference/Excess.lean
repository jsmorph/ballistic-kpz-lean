module

public import KPZ.Reference.Approximation
public import KPZ.Reference.DiagonalTail

@[expose] public section

namespace KPZ.Reference

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability

open Profiles KPZDirectedLandscape Intrinsic Drift Geodesics Set

variable {σ : LineLaw} {Q : FieldLaw} {τ : Time} {p : ℝ}
  {γ : ProbabilityMeasure Realization} {κ : ℕ → ℕ}

def gap (τ : Time) (p : ℝ) (y : ℚ) (n : ℕ) (w : Draw) :=
  excess p τ.val y w.1.1 w.1.2 w.2.1 n

theorem measurable_value (p : ℝ) (τ : Time) (y : ℚ) (n : ℕ) :
    Measurable (fun w : Draw => valueAt p τ.val y w.1.1 w.1.2 w.2.1 n) := by
  change Measurable (fun w => (observe τ.val n (discrete p n w)).2 y)
  fun_prop

theorem measurable_gap (τ : Time) (p : ℝ) (y : ℚ) (n : ℕ) :
    Measurable (gap τ p y n) :=
  (measurable_value _ _ _ _).sup measurable_const

theorem Coupled.excess_bound (h : Coupled Q τ γ κ) (hb : Brownian.Law σ 2)
    (p : ℝ) (y : ℚ) : BoundedMean (draws σ γ) (gap τ p y) := by
  let U (q : ℝ) := |q*y + τ.val*q^2/4| + 1
  have hp (q : ℝ) : 0 < U q := by unfold U; positivity
  have ht (q : ℝ) : ∀ᶠ n in atTop, predicted q τ.val y n ≤ U q :=
    ((predicted_limit q y τ.property.le).eventually_lt_const
      (lt_add_of_le_of_pos (le_abs_self _) zero_lt_one)).mono fun _ hn => hn.le
  let K := max (U (p-2)) (max (U p) (U (p+2)))
  have hK : 0 < K := (hp _).trans_le (le_max_left _ _)
  refine ⟨2*exp K,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0,rate_eq (p-2),rate_eq p,rate_eq (p+2),
    ht (p-2),ht p,ht (p+2),reachable τ.property y 0] with n hn h₁ h₂ h₃ ha hb' hc hi
  have hj := hi.2
  rw [site_zero,add_comm] at hj
  have hu := stationary_bound hn hj hK.le h₁ h₂ h₃ (ha.trans (le_max_left _ _))
    (hb'.trans ((le_max_left _ _).trans (le_max_right _ _)))
    (hc.trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hv := (scaled_mean τ.val y hn h₂).1
  have he : (∫ w, max (scaledOutput τ.val y n w) 0 ∂process (rate p n)) ≤ 2*exp K := by
    have hw := positive_mean hv zero_lt_one (by positivity : (0:ℝ) ≤ 2*exp K)
    simpa only [one_mul] using hw (by simpa only [weight,one_mul] using hu)
  have hh : HasMean (process (rate p n)) (fun w => max (scaledOutput τ.val y n w) 0)
      (∫ w, max (scaledOutput τ.val y n w) 0 ∂process (rate p n)) :=
    ⟨hv.sup (integrable_const 0),rfl⟩
  have hg := hh.comp (h.discrete_law hb p hn)
  exact ⟨hg.1,ae_of_all _ fun w => le_max_right _ _,hg.2.trans_le he⟩

theorem Coupled.total_bound (h : Coupled Q τ γ κ) (hb : Brownian.Law σ 2)
    (p : ℝ) (y : ℚ) :
    BoundedMean (draws σ γ) (fun n w => total p τ.val y w.1.1 w.1.2 w.2.1 n) :=
  (h.excess_bound hb (p+1) y).add (h.excess_bound hb (p-1) y)

end
end KPZ.Reference
