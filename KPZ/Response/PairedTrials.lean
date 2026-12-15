module

public import KPZ.Response.EarlierTests
public import KPZ.Response.RadiusBlocks

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

open Trials

namespace Trial

variable {N : ℝ≥0} {C L r δ : ℝ} {e f : Experiment} {M B : ℕ}
  {x : Experiment.Bulk (markedLaw N) e N δ} {y : Experiment.Bulk (markedLaw N) f N δ}

def safe (t : Fin M → Trial N C) (e f : Experiment) (L r : ℝ) :=
  {p | (∀ i, p ∈ (t i).inner ∩ (t i).outer → Originals e f N L (t i).window p) ∧
    10 * total (fun i => ((t i).opportunity e f L r)ᶜ) p ≤ M}

theorem safe_measurable (t : Fin M → Trial N C) (e f : Experiment) (L r : ℝ) :
    MeasurableSet (safe t e f L r) := by
  simp only [safe,Set.ofPred_and,Set.ofPred_forall,imp_iff_not_or,Set.ofPred_or]
  refine MeasurableSet.inter (MeasurableSet.iInter fun i => ?_) ?_
  · exact ((t i).inner_measurable.inter (t i).outer_measurable).compl.union
      (originals_measurable e f N L (t i).window)
  · exact measurableSet_le (measurable_const.mul (measurable_total
      (fun i => ((t i).opportunity_measurable e f L r).compl))) measurable_const

def Spaced (t : Fin M → Trial N C) (B : ℕ) : Prop :=
  ∀ i j, i.val+B ≤ j.val → Earlier (t i) (t j)

variable {t : Fin M → Trial N C}

def tests (hx : Masked L x) (hy : Masked L y) (hL : 0 ≤ L) (hB : 0 < B)
    (hM : 8*B ≤ M) (hs : Spaced t B) (r : ℝ) :
    Tests (pairLaw N) (x.H y) (x.W y) (M/(2*B)) B C r where
  safe := safe t e f L r
  success i j := (t (slot M B i j)).good e f L
  opportunity i j := (t (slot M B i j)).opportunity e f L r
  measurable_safe := safe_measurable t e f L r
  measurable_success _ _ := good_measurable _ _ _ _
  measurable_opportunity _ _ := opportunity_measurable _ _ _ _ _
  frequency p hp := block_frequency (fun i => (t i).opportunity e f L r) p hB hM hp.2
  swaps s := swaps (t := fun i => t (slot M B i (s i)))
    (fun _ _ hij => hs _ _ (slot_gap hij _ _)) hx hy hL
  changes s := changes (t := fun i => t (slot M B i (s i))) (r := r)
    (fun _ _ hij => hs _ _ (slot_gap hij _ _)) hx hy hL
    (fun _ hp _ ho => hp.1 _ ⟨ho.1,ho.2.1.1⟩)

/-- The paired comparison from the weighted exceptional-mass estimate of
(plex-opportunities), including the discarded final block of radii. -/
theorem hasTrials (hx : Masked L x) (hy : Masked L y) (hL : 0 ≤ L)
    (hB : 0 < B) (hM : 8*B ≤ M) (hs : Spaced t B)
    (hu : (weighted (pairLaw N) (x.W y)).real (safe t e f L r)ᶜ ≤ δ)
    {m : ℝ} (hm : m ≤ ((M/(2*B)/3 : ℕ) : ℝ)) : e.HasTrials f N δ C r m :=
  ⟨Sample,Sample,inferInstance,inferInstance,markedLaw N,markedLaw N,x,y,
    M/(2*B),B,M/(2*B)/3,tests hx hy hL hB hM hs r,hB,Nat.mul_div_le _ _,hm,hu⟩

end Trial

end Coordinates

end Response

end
end KPZ
