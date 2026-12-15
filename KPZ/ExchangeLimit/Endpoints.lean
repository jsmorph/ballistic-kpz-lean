module

public import KPZ.ExchangeLimit.Window
public import KPZ.Exchange.Shift
public import KPZ.Flat.Endpoints
public import KPZ.Reconstruction.Basic

@[expose] public section

namespace KPZ.ExchangeLimit

open MeasureTheory ProbabilityTheory Filter Topology Real Set
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Comparison.Endpoint
open scoped NNReal ENNReal
noncomputable section

variable {σ ρ ν : LineLaw} {Q : FieldLaw} {τ : Time} {F : Passage} {f g : Line}
  {P : FieldLaw} {a b c d x y z v p q s t u ε δ C R : ℝ} {w : Pair} {n m : ℕ}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

open Jump.Fixed Exchange
open Flat (Double)

theorem first (hp : Normalized σ P) (hq : Normalized σ Q)
    (τ : Time) (p y : ℝ) :
    ∀ᵐ v ∂((σ.prod Q).prod P : Measure Double),
      Tendsto (fun n => through (span n) τ p y v) atTop
        (𝓝 (full τ p (v.1.1,v.2) y)) := by
  obtain ⟨e,he,h⟩ := short_grid hq.bounds p
  have hv := (Flat.past σ P Q).quasiMeasurePreserving.ae h
  have hs (n : ℕ) : MeasurePreserving
      (fun v : Double => (TiltLaw.advance (span n) p v.1,v.2))
      ((σ.prod Q).prod P : Measure Double) (σ.prod P) :=
    (hq.stationary _ _).prod (MeasurePreserving.id _)
  filter_upwards [hv,caps hp.bounds τ p y hs,
    caps hp.bounds τ p y (fun _ => Flat.future σ P Q)] with v hv hl hr
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hv,hl,hr,he.eventually_lt_const hε] with n hn hl hr he
  rw [Real.dist_eq]
  exact (capped_diff ((shifted (span n) p v.1).capped hl) hr hn).trans_lt he

theorem last (hp : Normalized σ P) (hq : Normalized σ Q)
    (τ : Time) (p y : ℝ) :
    ∀ᵐ v ∂((σ.prod Q).prod P : Measure Double),
      Tendsto (fun n => through τ (span n) p y v) atTop (𝓝 (full τ p v.1 y)) := by
  obtain ⟨e,he,h⟩ := short_grid hp.bounds p
  have hs : MeasurePreserving (fun v : Double => (TiltLaw.advance τ p v.1,v.2))
      ((σ.prod Q).prod P : Measure Double) (σ.prod P) :=
    (hq.stationary _ _).prod (MeasurePreserving.id _)
  filter_upwards [hs.quasiMeasurePreserving.ae h,
    hs.quasiMeasurePreserving.ae (ae_all_iff.mpr fun n => Bracket.stable hp (span n))]
    with v hv hl
  rw [Metric.tendsto_nhds]
  intro ε hε
  have ht := Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hv,ht.eventually_ge_atTop |y|,he.eventually_lt_const hε] with n hn hy he
  have hi (x : ℝ) : full τ p v.1 x = (TiltLaw.advance τ p v.1 + linearDrift p) x +
      full τ p v.1 0 := by rw [advance_eq,sub_add_cancel]
  rw [Real.dist_eq,through,shift_evolve hi ((hl n).linear p),hi y,add_sub_add_right_eq_sub]
  exact (hn y hy).trans_lt he

theorem agreement (hp : Normalized σ P) (hq : Normalized σ Q)
    (he : ∀ (τ : Time) (n m : ℕ) (p y : Fin m → ℝ), IdentDistrib
      (blend (span n) τ p y) (blend τ (span n) p y)
      ((σ.prod Q).prod P : Measure Double) ((σ.prod Q).prod P)) :
    Reconstruction.Agreement σ P Q := by
  intro τ m p y
  have hl := Flat.future σ P Q
  have hr := Flat.past σ P Q
  have hm := Reconstruction.measurable_test τ p y
  have h₁ := tendstoInDistribution_of_ae_tendsto
    (μ' := ((σ.prod Q).prod P : Measure Double)) (l := atTop)
    (fun n => (measurable_blend (span n) τ p y).aemeasurable)
    ((hm.comp hl.measurable).aemeasurable) (by
      filter_upwards [ae_all_iff.mpr (fun i => first hp hq τ (p i) (y i))] with v hv
      exact tendsto_const_nhds.prodMk_nhds (tendsto_pi_nhds.mpr hv))
  have h₂ := tendstoInDistribution_of_ae_tendsto
    (μ' := ((σ.prod Q).prod P : Measure Double)) (l := atTop)
    (fun n => (measurable_blend τ (span n) p y).aemeasurable)
    ((hm.comp hr.measurable).aemeasurable) (by
      filter_upwards [ae_all_iff.mpr (fun i => last hp hq τ (p i) (y i))] with v hv
      exact tendsto_const_nhds.prodMk_nhds (tendsto_pi_nhds.mpr hv))
  have ht := tendsto_nhds_unique_of_eventuallyEq h₁.tendsto h₂.tendsto
    (Eventually.of_forall fun n => Subtype.ext (he τ n m p y).map_eq)
  refine ⟨hm.aemeasurable,hm.aemeasurable,?_⟩
  rw [← hl.map_eq,← hr.map_eq,Measure.map_map hm hl.measurable,Measure.map_map hm hr.measurable]
  exact congrArg ProbabilityMeasure.toMeasure ht

end
end KPZ.ExchangeLimit
