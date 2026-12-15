module

public import KPZ.Reference.Excess

@[expose] public section

namespace KPZ.Reference

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability

open Profiles KPZDirectedLandscape Intrinsic Drift Geodesics Set

variable {σ : LineLaw} {Q : FieldLaw} {τ : Time} {p : ℝ}
  {γ : ProbabilityMeasure Realization} {κ : ℕ → ℕ}

def Coercivity (Q : FieldLaw) :=
  ∃ η : ℝ, 0 < η ∧ ∀ᵐ F ∂(Q : Measure Passage), Free.Coercive η F

theorem optimized (hs : Flat.Growth σ) (hQ : Laws.Limit Q) (hc : Coercivity Q) :
    ∀ᵐ w ∂(σ.prod Q : Measure Pair), ∀ (τ : Time) (g : Line) {A : ℝ≥0},
      LipschitzWith A g → localized τ (addDrift g w) := by
  obtain ⟨η,hη,h⟩ := hc
  rw [ProbabilityMeasure.toMeasure_prod]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hs,
    Measure.quasiMeasurePreserving_snd.ae (hQ.reversal.quasiMeasurePreserving.ae h)]
    with w hx hf t g A hg
  obtain ⟨B,K,hK,hB⟩ := Drift.linear hx hg
  exact Drift.localize t hf hη hK hB

theorem Coupled.output (h : Coupled Q τ γ κ) (hb : Brownian.Law σ 2) (hs : Flat.Growth σ)
    (hQ : Laws.Limit Q) (hc : Coercivity Q) (p : ℝ) (y : ℚ) :
    TendstoInMeasure (draws σ γ) (fun n w => (observe τ.val (κ n) (discrete p (κ n) w)).2 y)
      atTop (fun w => (limitPair τ p (limiting w)).2 y) := by
  refine ((h.total_bound hb p y).comp h.diverges).convergence
    (fun n => measurable_value p τ y (κ n))
    (fun n => (measurable_gap τ (p+1) y (κ n)).add (measurable_gap τ (p-1) y (κ n)))
    ((measurable_pi_apply _).comp (measurable_snd.comp
      ((measurable_limitPair _ _).comp (h.limiting_law σ).measurable))) ?_
  have hx : ∀ᵐ w ∂draws σ γ, Regular w.1.1 :=
    (measurePreserving_fst.comp measurePreserving_fst).quasiMeasurePreserving.ae regular_ae
  have hf : ∀ᵐ w ∂draws σ γ, w.1.2 0 = 0 ∧ Sublinear w.1.2 :=
    (measurePreserving_snd.comp measurePreserving_fst).quasiMeasurePreserving.ae
      ((pinned hb).and hs)
  have hz : ∀ᵐ w ∂draws σ γ, KernelLimit τ w.2.1 w.2.2 κ :=
    Measure.quasiMeasurePreserving_snd.ae h.limit
  filter_upwards [hx,hf,hz,(h.limiting_law σ).quasiMeasurePreserving.ae (optimized hs hQ hc)]
    with w hw hv hk hl M ε hε
  exact eventually_close hw hv.1 hv.2 hv.2 h.diverges hk (hl τ (linearDrift p)
    (linearDrift_lipschitz (A := ⟨|p|,abs_nonneg p⟩) le_rfl)) y M hε

theorem Approximation.joint (ha : Approximation Q) (hb : Brownian.Law σ 2)
    (hs : Flat.Growth σ) (hQ : Laws.Limit Q) (hc : Coercivity Q)
    (τ : Time) (p : ℝ) : Joint σ Q τ p := by
  obtain ⟨γ,κ,h⟩ := ha τ
  exact joint_of_coordinates h.diverges (fun n => measurable_discrete p (κ n))
    ((h.diverges.eventually (eventually_gt_atTop 0)).mono (fun _ hn => h.discrete_law hb p hn))
    (h.limiting_law σ) ((input_coordinates hb γ τ p).mono fun _ ht => ht.comp h.diverges)
    (h.output hb hs hQ hc p)

theorem Approximation.adjoint (ha : Approximation Q) (hb : Brownian.Law σ 2)
    (hs : Flat.Growth σ) (hQ : Laws.Limit Q) (hc : Coercivity Q) :
    Flat.Adjoint σ Q :=
  adjoint_of_joint hb (fun t => ha.joint hb hs hQ hc t 0)

theorem Approximation.stationary (ha : Approximation Q) (hb : Brownian.Law σ 2)
    (hs : Flat.Growth σ) (hQ : Laws.Limit Q) (hc : Coercivity Q) (t : Time) (p : ℝ) :
    MeasurePreserving (TiltLaw.advance t p) (σ.prod Q : Measure Pair) σ :=
  (ha.joint hb hs hQ hc t p).stationary

end
end KPZ.Reference
