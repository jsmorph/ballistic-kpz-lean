module

public import KPZ.Reference.Approximation

@[expose] public section

namespace KPZ.Reference

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability

open Profiles KPZDirectedLandscape Intrinsic Drift Geodesics Set

variable {σ : LineLaw} {Q : FieldLaw} {τ : Time} {p : ℝ}
  {γ : ProbabilityMeasure Realization}

def gap (τ : Time) (p : ℝ) (y : ℚ) (n : ℕ) (w : Draw) :=
  excess p τ.val y w.1.1 w.1.2 w.2.1 n

theorem measurable_value (p : ℝ) (τ : Time) (y : ℚ) (n : ℕ) :
    Measurable (fun w : Draw => valueAt p τ.val y w.1.1 w.1.2 w.2.1 n) := by
  change Measurable (fun w => (observe τ.val n (discrete p n w)).2 y)
  fun_prop

theorem measurable_gap (τ : Time) (p : ℝ) (y : ℚ) (n : ℕ) :
    Measurable (gap τ p y n) :=
  (measurable_value _ _ _ _).sub ((continuous_kernel τ.val y n 0).measurable.comp
    ((measurable_pi_apply n).comp (measurable_fst.comp measurable_snd)))

theorem Coupled.excess_bound (h : Coupled Q τ γ) (hb : Brownian.Law σ 2)
    (hm : MeanFloor τ) (p : ℝ) (y : ℚ) :
    BoundedMean (draws σ γ) (gap τ p y) := by
  obtain ⟨C,hC,hf⟩ := hm y
  let a := p*y + τ.val*p^2/4
  have ht := (predicted_limit p y τ.property.le).eventually_lt_const
    (lt_add_one a)
  refine ⟨|a|+1+C,by positivity,?_⟩
  filter_upwards [hf,ht,eventually_gt_atTop 0,rate_eq p,reachable τ.property y 0]
    with n hn hl h₀ hr hi
  rw [site_zero] at hi
  have hv := (scaled_mean τ.val y h₀ hr).comp (h.discrete_law hb p h₀)
  have hk : HasMean field (fun z => kernel τ.val y n z 0)
      (∫ z, kernel τ.val y n z 0 ∂field) := ⟨integrable_kernel _ _ _ _,rfl⟩
  have hp : MeasurePreserving (fun w : Draw => w.2.1 n) (draws σ γ) field :=
    (h.lattice n).comp measurePreserving_snd
  have hg := hv.sub (hk.comp hp)
  refine ⟨hg.1,ae_of_all _ fun w => excess_nonneg p hi w.1.1 w.1.2 w.2.1,hg.2.trans_le ?_⟩
  linarith only [hn,hl,le_abs_self a]

theorem Coupled.total_bound (h : Coupled Q τ γ) (hb : Brownian.Law σ 2)
    (hm : MeanFloor τ) (p : ℝ) (y : ℚ) :
    BoundedMean (draws σ γ) (fun n w => total p τ.val y w.1.1 w.1.2 w.2.1 n) :=
  (h.excess_bound hb hm (p+1) y).add (h.excess_bound hb hm (p-1) y)

end
end KPZ.Reference
