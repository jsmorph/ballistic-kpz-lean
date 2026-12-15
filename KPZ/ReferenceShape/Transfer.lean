module

public import KPZ.ReferenceShape.Often

@[expose] public section

namespace KPZ.ReferenceShape

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability
open Reference Set Comparison.Endpoint
open Response (walk)

variable {m : ℕ} {i j k : ℤ} {x y z r s d t u v : ℝ} {a b c : Rate}
open ReferenceSpatial ReferenceCompact

variable {l : ℤ} {D R : ℝ} {w : State}
open Profiles KPZDirectedLandscape Intrinsic Drift Geodesics

variable {τ : Time} {Q : FieldLaw} {γ : ProbabilityMeasure Realization} {n : ℕ}

theorem row_at_zero {κ : ℕ → ℕ} (h : Coupled Q τ γ κ) (hu : 1 ≤ u) (hr : 1 ≤ R)
    (hy : |y| < R*canonicalWidth τ) (hy' : |y+canonicalWidth τ| < R*canonicalWidth τ) :
    Except (Q : Measure Passage) (36*exp (-u)) (RowBound τ 0 y u R) := by
  have hf := fixed_interval τ hu y hr hy hy'
  have he := often (μ := (γ : Measure Realization)) (by positivity : 0 ≤ 36*exp (-u))
    (P := fun n v => ∀ t ∈ Icc y (y+canonicalWidth τ),
      |Reference.kernel τ.val t (κ n) (v.1 (κ n)) 0 + charge τ y (κ n)| ≤ slack u R*canonicalHeight τ)
    ((h.diverges.eventually hf).mono (fun n hn => hn.pull (h.lattice (κ n))))
  have hm : MeasurableSet {F | ¬ RowBound τ 0 y u R F} := closed_row.measurableSet.compl
  rw [Comparison.Endpoint.Except,← h.landscape.measureReal_preimage hm.nullMeasurableSet]
  change Except (γ : Measure Realization) _ (fun v => RowBound τ 0 y u R v.2)
  apply he.eventually
  filter_upwards [h.limit] with v hv hw
  apply extend_rational
  intro t ht
  have htend := hv t id (fun _ => 0) 0 tendsto_id (by
    simpa only [Reference.position,Int.cast_zero,zero_div] using
      (tendsto_const_nhds (x := (0:ℝ)) (f := (atTop : Filter ℕ))))
  apply le_of_tendsto_of_tendsto_of_frequently (htend.add ((charge_limit τ y).comp h.diverges) |>.abs)
    tendsto_const_nhds
  exact hw.mono fun _ hn => hn t ht

theorem row_limit (ha : Approximation Q) (ht : ∀ x s, MeasurePreserving
    (shiftField x s) (Q : Measure Passage) Q) (τ : Time) (hu : 1 ≤ u) (hr : 1 ≤ R)
    (hy : |y-x| < R*canonicalWidth τ) (hy' : |y+canonicalWidth τ-x| < R*canonicalWidth τ) :
    Except (Q : Measure Passage) (36*exp (-u)) (RowBound τ x y u R) := by
  obtain ⟨γ,κ,h⟩ := ha τ
  rw [show y+canonicalWidth τ-x = y-x+canonicalWidth τ by ring] at hy'
  refine ((row_at_zero h hu hr hy hy').pull (ht x 0)).imp ?_
  intro F hF t hti
  specialize hF (t-x) ⟨by linarith [hti.1],by linarith [hti.2]⟩
  simpa [shiftField,fieldAt] using hF

end
end KPZ.ReferenceShape
