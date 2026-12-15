module

public import KPZ.Gain.Track

@[expose] public section

namespace KPZ.Gain

open MeasureTheory ProbabilityTheory Filter Real
open Response Response.Coordinates
open scoped ENNReal NNReal
noncomputable section

variable {n N M : ℕ} {K : Type} {s : ℝ≥0}

open Range Fields Calibration Barrier
open CurvatureVariance.Infra.Entropy

variable {L T : ℕ} {P : Partition s K} {u δ α : ℝ}
open MarkedRows
open scoped BigOperators
variable {C : ℝ} {i : Fin n} {k : K}

open Classical in
theorem count_bound {Ω J : Type*} [MeasurableSpace Ω] [Fintype J] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (E : J → Set Ω) (hE : ∀ j, MeasurableSet (E j))
    {f : Ω → ℝ} (hf : Integrable f μ)
    (h : ∀ᵐ ω ∂μ, ((Finset.univ.filter fun j => ω ∈ E j).card : ℝ) ≤ f ω) :
    ∑ j, μ.real (E j) ≤ ∫ ω, f ω ∂μ := by
  have hi (j : J) : Integrable ((E j).indicator (1 : Ω → ℝ)) μ :=
    (integrable_const _).indicator (hE j)
  simp_rw [← integral_indicator_one (μ:=μ) (hE _)]
  rw [← integral_finsetSum _ fun j _ => hi j]
  apply integral_mono_ae (integrable_finsetSum _ fun j _ => hi j) hf
  filter_upwards [h] with ω hω
  simpa only [Set.indicator,Pi.one_apply,Finset.sum_boole] using hω

theorem mono_prob {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A B : Set Ω} (h : ∀ᵐ ω ∂μ, ω ∈ A → ω ∈ B) : μ.real A ≤ μ.real B :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)

namespace Selection

variable (q : Selection s n C) (P : Partition s K)

def center (i : Fin n) (m : ℕ) (ω : Sample n) := q.x ω i.val + column s m

theorem center_measurable (i : Fin n) (m : ℕ) : Measurable (q.center i m) :=
  ((measurable_pi_apply i.val).comp q.mx).add_const _

theorem center_test (i : Fin n) (m : ℕ) (p : ℤ → Prop) :
    MeasurableSet {ω | p (q.center i m ω)} :=
  (q.center_measurable i m) (show MeasurableSet {z | p z} from .of_discrete)

def touched (i : Fin n) (m : ℕ) (k : K) :=
  {ω | P.hit k (q.center i m ω) (q.R i ω)}

def missed (i : Fin n) (m : ℕ) :=
  {ω | ¬P.padded (q.center i m ω) (q.R i ω)}

theorem reaches_measurable (i : Fin n) (m : ℕ) (y : ℤ) :
    MeasurableSet {ω | |(y:ℝ)-q.center i m ω| ≤ q.R i ω*spatialWidth s} := by
  apply measurableSet_le _ ((q.mr i).mul_const _)
  exact (Measurable.of_discrete (f:=fun z : ℤ => |(y:ℝ)-z|)).comp (q.center_measurable i m)

theorem touched_measurable (i : Fin n) (m : ℕ) (k : K) :
    MeasurableSet (q.touched P i m k) := by
  simp only [touched, Partition.hit,Set.ofPred_and,Set.ofPred_exists]
  apply MeasurableSet.inter (q.center_test i m fun _ => P.active k)
  exact MeasurableSet.iUnion fun y => (q.center_test i m fun _ => P.tag y = k).inter
    (q.reaches_measurable _ _ _)

theorem missed_measurable (i : Fin n) (m : ℕ) :
    MeasurableSet (q.missed P i m) := by
  unfold missed
  change MeasurableSet {ω | P.padded (q.center i m ω) (q.R i ω)}ᶜ
  apply MeasurableSet.compl
  simp only [Partition.padded, Set.ofPred_and, Set.ofPred_forall]
  refine (q.center_test i m (fun z => P.active (P.tag z))).inter (MeasurableSet.iInter fun y => ?_)
  exact (q.reaches_measurable i m y).imp (q.center_test i m (fun z => P.tag y = P.tag z))

end Selection

end
end KPZ.Gain
