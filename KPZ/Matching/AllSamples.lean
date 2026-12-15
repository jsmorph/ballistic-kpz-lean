module

public import KPZ.Matching.Aligned
public import KPZ.Matching.Horizons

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

theorem every_ae (N : ℝ≥0) (w : Window) {F : Sample → Prop}
    (h : ∀ᵐ x ∂markedLaw N, F x) : ∀ᵐ q ∂pairLaw N, Every w F q := by
  have hm : ∀ᵐ q ∂pairLaw N, F q.1 ∧ F q.2 :=
    (Measure.quasiMeasurePreserving_fst.ae h).and (Measure.quasiMeasurePreserving_snd.ae h)
  filter_upwards [hm,(exchange_law N w.box).quasiMeasurePreserving.ae hm] with _ h₁ h₂
  exact Every.of_pair h₁ h₂

theorem prepared_ae (N : ℝ≥0) (w : Window) (hR : R.Countable)
    (hr : ∀ᵐ y ∂law, Annulus.Sampled R y) :
    ∀ᵐ q ∂pairLaw N, Every w (Prepared R N) q :=
  every_ae N w ((Measure.quasiMeasurePreserving_snd.ae hr).and (sampled N hR))

theorem fill_ae (N : ℝ≥0) (w : Window) (hR : R.Countable)
    (hr : ∀ᵐ y ∂law, Annulus.Sampled R y) :
    ∀ᵐ q ∂pairLaw N, ∀ᵐ u ∂freshLaw, Every w (Prepared R N) (replace w.hole q u) :=
  Measure.ae_ae_of_ae_prod ((replace_law N w.hole).quasiMeasurePreserving.ae
    (prepared_ae N w hR hr))

theorem modify_ae (N : ℝ≥0) (w : Window) (hR : R.Countable)
    (hr : ∀ᵐ y ∂law, Annulus.Sampled R y) {I J : Set Tile} (a : Modification I J C) :
    ∀ᵐ q ∂pairLaw N, ∀ᵐ z ∂a.ν, ∀ᵐ u ∂freshLaw,
      Every w (Prepared R N) (replace w.hole (a.apply (q,z)) u) := by
  have hq : QuasiMeasurePreserving a.apply ((pairLaw N).prod a.ν) (pairLaw N) :=
    ⟨a.apply_measurable.aemeasurable,(Measure.absolutelyContinuous_of_le
      (a.apply_density N)).trans Measure.smul_absolutelyContinuous⟩
  exact Measure.ae_ae_of_ae_prod (hq.ae (fill_ae N w hR hr))

def Controls (T : Scale) (E : Set Points) :=
  ∀ q ∈ E, Annulus.Sampled T.S q.1.2 → Annulus.Sampled T.S q.2.2 →
    RegularOn T q.1.2 ∧ RegularOn T q.2.2

theorem Controls.every {E : Set Points} (he : Controls T E) (h : Invariant w.box E)
    (hq : q ∈ E) (ha : Every w (Prepared T.S N) q) : Every w (regularRows T) q := by
  have h₁ := ha false false
  have h₂ := ha true true
  rw [first] at h₁
  rw [second] at h₂
  exact Every.of_pair (he q hq h₁.1 h₂.1)
    (he _ ((h q).mpr hq) (ha false true).1 (ha true false).1)

def AllFillings (f g : Experiment) (N : ℝ≥0) (L : ℝ) (w : Window) (E : Set Points)
    (q q' : Points) :=
  ∀ᵐ u ∂freshLaw, replace w.hole q u ∈ E →
    Coordinates.Aligned f g N L w q (replace w.hole q' u)

end
end KPZ.Matching
