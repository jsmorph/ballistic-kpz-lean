module

public import KPZ.Matching.AllSamples

@[expose] public section

namespace KPZ.Matching

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Response Response.Coordinates Response.Coordinates.Band
open Response.Coordinates.Geometry

open ShortRows

variable {N : ℝ≥0} {T : Scale} {w : Window} {ℓ : ℕ} {R : Set ℝ}
    {s : Row → ℝ} {Y Z U : Pair} {y z u : Input} {a b D δ H e p C η L : ℝ}
    {m x : ℤ}

variable {i j : Bool}

variable {f g : Experiment} {q : Points} {r₀ : Bool → ℝ}

theorem wins_ae (N : ℝ≥0) {r : ℝ≥0} (ht : r = 2^ℓ)
    (a : ShortRows.Trial R D δ H e η C p ℓ w) :
    ∀ᵐ q ∂pairLaw N, (group q).2 ∈ a.test →
      ∀ d : Targets lines r D δ, p ≤ a.modify.ν.real
        {x | Wins d R H e w a.saving (group q).2 (a.modify.act ((group q).2,x))} := by
  subst r
  have hm : QuasiMeasurePreserving (fun q => (group q).2) (pairLaw N) freshLaw :=
    Measure.quasiMeasurePreserving_snd.comp (group_law N).quasiMeasurePreserving
  filter_upwards [hm.ae a.chance] with q h hq d
  simpa only [Wins,Success,NNReal.coe_pow,NNReal.coe_ofNat] using h hq lines d

/-- The event of successful changes can depend on the two original systems.
It is chosen before the independent fillings are sampled. -/
theorem Dyadic.chance (h : Dyadic T w ℓ) (ht : T.Fine) (hL : 5*L ≤ T.τ*T.Z)
    (hR : T.S.Countable) (hr : ∀ᵐ y ∂law, Annulus.Sampled T.S y)
    (a : ShortRows.Trial T.S (T.B-1) T.δ T.H T.e η C p ℓ w)
    {E : Set Points} (hc : Controls T E) (hv : Invariant w.box E)
    (N : ℝ≥0) (f g : Experiment) :
    ∀ᵐ q ∂pairLaw N, q ∈ E → (group q).2 ∈ a.test →
      OriginalAt T f N q.1.1 q.1.2 → OriginalAt T g N q.2.1 q.2.2 →
      p ≤ a.modify.ν.real {x | AllFillings f g N L w E q (a.modify.apply (q,x))} := by
  filter_upwards [prepared_ae N w hR hr,fill_ae N w hR hr,modify_ae N w hR hr a.modify,
    wins_ae N h.scale a] with q hy ho hn hw hq hq' hf hg
  obtain ⟨r₀,⟨P⟩⟩ := seeds hy (hc.every hv hq hy) hf hg
  refine le_trans (hw hq' (fun i => (P i).data)) ?_
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [hn] with x hx hwin
  filter_upwards [ho,hx] with u hu hu' htest
  exact h.aligned (q' := a.modify.apply (q,x)) ht hL P a.large
    (a.modify.support _ x) rfl hwin hu hu' (hc.every hv htest hu)

end
end KPZ.Matching
