module

public import KPZ.Jump.Force.Count

@[expose] public section

namespace KPZ.Jump

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Comparison.Endpoint Set
open ProbabilityTheory Spatial

variable {F : Passage} {ν : FieldLaw} {σ : LineLaw} {τ : Time} {w : Pair} {f g : Line}
  {a b c d e l p q r s t u v x y z α β δ ε η : ℝ}
  {B C D H K L M N Q R U X Y Z : ℝ} {A T V : ℝ≥0} {i j n m k : ℕ}
open Response (NormBound)

namespace Force

variable {ρ : ProbabilityMeasure ℝ}

def Winner (τ : Time) (R : ℝ) (w : Pair) :=
  ∃ v : ℝ, |v| ≤ R ∧ ∀ x : ℝ, offer τ w 0 x ≤ offer τ w 0 v

theorem winner {w : Pair} (h : Bound canonicalHeight canonicalWidth C p τ u w 0)
    (hr : C*u^p*canonicalWidth τ ≤ R) : Winner τ R w := by
  obtain ⟨⟨v,he⟩,hh⟩ := h.stable.maximizes 0
  exact ⟨v,by simpa using (h.optimizer he).trans hr,
    fun x => (hh (mem_range_self x)).trans_eq he.symm⟩

theorem continuous_move : Continuous (fun p : ℝ × Pair => TiltLaw.move p.1 p.2) := by
  refine Continuous.prodMk (continuous_recenter.comp
    (continuous_fst.prodMk continuous_snd.fst)) ?_
  apply ContinuousMap.continuous_of_continuous_uncurry
  unfold Function.uncurry
  simp only [shiftField,ContinuousMap.comp_apply,ContinuousMap.coe_mk]
  fun_prop

theorem offer_move (τ : Time) (y : ℝ) (w : Pair) (v : ℝ) :
    offer τ (TiltLaw.move (-y) w) y v = offer τ w 0 (v-y) - w.1 (-y) := by
  simp [offer,TiltLaw.move,shiftField,recenter,fieldAt,sub_eq_add_neg]
  ring

theorem location (hw : Winner τ R w) (hδ : 0 < δ)
    (hM : |z|+B+R ≤ M) (x : ℝ)
    (hc : ∀ x y : ℝ, x ≤ y → (ρ : Measure ℝ).real (Icc x y) ≤ C*(y-x))
    (hb : ∀ᵐ W ∂(ρ : Measure ℝ), |W| ≤ B) :
    (ρ : Measure ℝ).real {W | Forced M δ x τ (z+W) (TiltLaw.move (-(z+W)) w)} ≤
      C * (2*δ^2) := by
  obtain ⟨v,hv,hm⟩ := hw
  let a := x-v-z-δ^2
  let b := x-v-z+δ^2
  have he : b-a = 2*δ^2 := by unfold a b;ring
  have hab : a ≤ b := sub_nonneg.mp (he.symm ▸ (show 0 ≤ 2*δ^2 by positivity))
  refine le_trans ?_ ((hc a b hab).trans_eq (by rw [he]))
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [hb] with W hW hF
  have hv' : v+(z+W) ∈ Icc (-M) M := by
    apply abs_le.mp
    exact (abs_add_le _ _).trans ((add_le_add hv ((abs_add_le _ _).trans
      (add_le_add le_rfl hW))).trans (by linarith only [hM]))
  have h₁ : Forced M δ x τ (z+W) (TiltLaw.move (-(z+W)) w) := hF
  have h₂ := h₁.distance hδ hv' (by
    rw [offer_move,offer_move,add_sub_cancel_right]
    exact sub_le_sub_right (hm _) _)
  obtain ⟨h₃,h₄⟩ := abs_lt.mp h₂
  exact ⟨by unfold a;linarith,by unfold b;linarith⟩

theorem averaged_location (h : Normalized σ ν) (hδ : 0 < δ)
    (hR : Except (σ.prod ν : Measure Pair) ε (Winner τ R))
    (hM : |z|+B+R ≤ M) (x : ℝ) (hC : 0 ≤ C)
    (hc : ∀ x y : ℝ, x ≤ y → (ρ : Measure ℝ).real (Icc x y) ≤ C*(y-x))
    (hb : ∀ᵐ W ∂(ρ : Measure ℝ), |W| ≤ B) :
    (∫ W, probability σ ν M δ x τ (z+W) ∂(ρ : Measure ℝ)) ≤ C*(2*δ^2)+ε := by
  let μ := (σ.prod ν : Measure Pair)
  let S := {p : ℝ × Pair | Forced M δ x τ (z+p.1) (TiltLaw.move (-(z+p.1)) p.2)}
  have hs : MeasurableSet S := (closed_forced (continuous_const.add continuous_fst)
    (continuous_move.comp ((continuous_const.add continuous_fst).neg.prodMk continuous_snd))
      _ _ _ _).measurableSet
  have he (W : ℝ) : probability σ ν M δ x τ (z+W) = μ.real {w | (W,w) ∈ S} := by
    have hm : MeasurePreserving (TiltLaw.move (-(z+W))) μ μ :=
      (recenter_law h.brownian _).prod (h.field.translations _ _)
    exact (hm.measureReal_preimage (measurable_forced M δ x τ (z+W)).nullMeasurableSet).symm
  simp_rw [he]
  rw [← probability_right hs,probability_left hs]
  let U := toMeasurable μ {w | ¬ Winner τ R w}
  have hu : MeasurableSet U := measurableSet_toMeasurable _ _
  have hp : μ.real U ≤ ε := by unfold U; rw [measureReal_def,measure_toMeasurable];exact hR
  have hi := partial_test (ρ : Measure ℝ) hs
  have hj := (indicator_test hu).integrable μ
  have ht : Integrable (fun w => C*(2*δ^2) + U.indicator (1 : Pair → ℝ) w) μ :=
    (integrable_const _).add hj
  refine le_trans (integral_mono (hi.integrable μ) ht ?_) ?_
  · intro w
    dsimp only
    by_cases hw : w ∈ U
    · rw [indicator_of_mem hw,Pi.one_apply]
      exact measureReal_le_one.trans (le_add_of_nonneg_left (by positivity))
    rw [indicator_of_notMem hw,add_zero]
    have hw' : Winner τ R w := by_contra fun hn => hw (subset_toMeasurable _ _ hn)
    exact location hw' hδ hM x hc hb
  rw [integral_add (integrable_const _) hj,integral_const,probReal_univ,one_smul,
    integral_indicator_one hu]
  exact add_le_add le_rfl hp

end Force

end
end KPZ.Jump
