module

public import KPZ.Range.Paths
public import KPZ.Superlinear.Theorem
public import KPZ.Centered.Theorem

@[expose] public section

namespace KPZ.Range

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals
open Comparison.Endpoint Comparison.Shape Comparison.Motion

variable {s : ℝ≥0} {C p r D A U H G R q v d t : ℝ} {i j o : ℤ} {S : Set ℝ}
  {ω : Slice} {ρ : Timeline} {B : Box} {m k : ℕ} {w : List Move}

theorem estimates : Comparison.Endpoint.Hypotheses :=
  ⟨angular_contraction,Centered.tail,beta_growth,superlinear_loss⟩

theorem full_law (s : ℝ≥0) : MeasurePreserving (fun ρ : Timeline => ρ (0,s)) process (clocks s) := by
  simpa [duration] using clock_law 0 s

theorem project {P : Slice → Prop} {a : ℝ} (hm : MeasurableSet {ω | P ω})
    (h : Except process a (fun ρ => P (ρ (0,s)))) : Except (clocks s) a P := by
  exact ((full_law s).measureReal_preimage hm.compl.nullMeasurableSet).symm.le.trans h

theorem bounded :
    ∃ C p : ℝ, 1 ≤ C ∧ 1 ≤ p ∧ ∀ s : ℝ≥0, 1 ≤ s → ∀ r : ℝ, 1 ≤ r →
      Except (clocks s) (C*exp (-r)) (Bounded s C p r) := by
  obtain ⟨C,p,hC,hp,h⟩ := tracks estimates
  refine ⟨C,p,hC,hp,?_⟩
  intro s hs r hr
  apply project (measurable_Bounded _ _ _ _)
  apply (h _ (cuts_countable s) s hs (start_mem s) (finish_mem s) r hr).eventually
  exact (regular s).mono fun _ hh => hh.bounded

theorem safe :
    ∃ C p : ℝ, 1 ≤ C ∧ 1 ≤ p ∧ ∀ s : ℝ≥0, 1 ≤ s → ∀ r : ℝ, 1 ≤ r →
      Except (clocks s) (C*exp (-r)) (Safe s C p r) := by
  obtain ⟨C,p,hC,hp,h⟩ := bounded
  refine ⟨C,p,hC,hp,fun s hs r hr => (h s hs r hr).eventually ?_⟩
  filter_upwards [clocks_consistent s,finite_depth s] with ω hc hd hb
  exact hb.safe hc hd

end
end KPZ.Range
