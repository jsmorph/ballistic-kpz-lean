module

public import KPZ.PassageMean
public import KPZ.PassageTail
public import KPZ.WordBound
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

namespace Target

variable (P : Target)

def Reachable := ∃ B, P.Feasible B

def arrived (ω : Slice) := ∃ B, P.hit (ω B)

def tail (t : ℝ) := clocks t.toNNReal {ω | ¬P.arrived ω}

def meanTime := (∫⁻ t in Set.Ioi (0 : ℝ), P.tail t).toReal

theorem meanTime_nonneg : 0 ≤ P.meanTime := ENNReal.toReal_nonneg

theorem measurable_arrived : MeasurableSet {ω | P.arrived ω} := by
  rw [show {ω | P.arrived ω} = ⋃ B, {ω : Slice | P.hit (ω B)} by ext; simp [arrived]]
  exact MeasurableSet.iUnion fun B => (show MeasurableSet {r | P.hit r} from
    .of_discrete).preimage (clocks_in 0 B).measurable

theorem hit_limit (t : ℝ≥0) :
    Tendsto (fun B => historyLaw B t {r | P.hit r}) atTop (𝓝 (clocks t {ω | P.arrived ω})) := by
  let S (B : Box) := {ω : Slice | Consistent ω ∧ P.hit (ω B)}
  have hm : Monotone S := fun _ _ h _ ⟨hc,hp⟩ => ⟨hc,P.mono (hc.sublist h) hp⟩
  have he (B : Box) : clocks t (S B) = historyLaw B t {r | P.hit r} := by
    rw [← (clocks_in t B).measure_preimage MeasurableSet.of_discrete.nullMeasurableSet]
    apply measure_congr
    filter_upwards [clocks_consistent t] with ω hc
    simp [S,hc]
  have hu : clocks t (⋃ B, S B) = clocks t {ω | P.arrived ω} := by
    apply measure_congr
    filter_upwards [clocks_consistent t] with ω hc
    simp [S,hc,arrived]
  rw [← hu]
  exact (tendsto_measure_iUnion_atTop hm).congr he

theorem miss_limit (t : ℝ≥0) :
    Tendsto (fun B => historyLaw B t {r | ¬P.hit r}) atTop
      (𝓝 (clocks t {ω | ¬P.arrived ω})) := by
  have hh := (ENNReal.tendsto_sub (a := 1) (.inl ENNReal.one_ne_top)).comp
    (tendsto_const_nhds.prodMk_nhds (P.hit_limit t))
  have he (B : Box) : historyLaw B t {r | ¬P.hit r} = 1 - historyLaw B t {r | P.hit r} :=
    prob_compl_eq_one_sub (show MeasurableSet {r | P.hit r} from .of_discrete)
  have hu : clocks t {ω | ¬P.arrived ω} = 1 - clocks t {ω | P.arrived ω} :=
    prob_compl_eq_one_sub P.measurable_arrived
  simp_rw [he,hu]
  exact hh

theorem survival_antitone {A B : Box} (h : A ⊆ B) (t : ℝ) :
    P.survival B t ≤ P.survival A t := by
  unfold survival
  rw [← (clocks_in _ B).measure_preimage MeasurableSet.of_discrete.nullMeasurableSet,
    ← (clocks_in _ A).measure_preimage MeasurableSet.of_discrete.nullMeasurableSet]
  apply measure_mono_ae
  filter_upwards [clocks_consistent t.toNNReal] with ω hc
  exact fun hn => mt (P.mono (hc.sublist h)) hn

theorem tail_le_survival (B : Box) (t : ℝ) : P.tail t ≤ P.survival B t := by
  unfold tail survival
  rw [← (clocks_in _ B).measure_preimage MeasurableSet.of_discrete.nullMeasurableSet]
  exact measure_mono fun ω h ho => h ⟨B,ho⟩

@[fun_prop] theorem measurable_tail : Measurable P.tail :=
  measurable_of_tendsto_metrizable' atTop P.measurable_survival
    (tendsto_pi_nhds.mpr fun t => P.miss_limit t.toNNReal)

variable {P} {A B : Box}

theorem Feasible.mono (h : P.Feasible A) (hAB : A ⊆ B) : P.Feasible B := by
  obtain ⟨ha,w,hw,hp⟩ := h
  exact ⟨ha.mono hAB,w,fun i hi => hAB (hw _ hi),hp⟩

theorem Reachable.eventually (h : P.Reachable) : ∀ᶠ B : Box in atTop, P.Feasible B := by
  obtain ⟨A,ha⟩ := h
  exact (eventually_ge_atTop A).mono fun _ h => ha.mono h

theorem Reachable.finite (h : P.Reachable) : (∫⁻ t in Set.Ioi (0 : ℝ), P.tail t) ≠ ⊤ := by
  obtain ⟨B,hB⟩ := h
  refine ((lintegral_mono (P.tail_le_survival B)).trans_lt ?_).ne
  rw [hB.mean]
  exact ENNReal.ofReal_lt_top

theorem Reachable.cost_limit (h : P.Reachable) :
    Tendsto (fun B => P.cost B []) atTop (𝓝 P.meanTime) := by
  obtain ⟨A,hA⟩ := h
  have hl : Tendsto (fun B => ∫⁻ t in Set.Ioi (0 : ℝ), P.survival B t) atTop
      (𝓝 (∫⁻ t in Set.Ioi (0 : ℝ), P.tail t)) := by
    apply tendsto_lintegral_filter_of_dominated_convergence (P.survival A)
    · exact Eventually.of_forall P.measurable_survival
    · filter_upwards [eventually_ge_atTop A] with B hB
      exact Eventually.of_forall (P.survival_antitone hB)
    · rw [hA.mean]
      exact ENNReal.ofReal_ne_top
    · exact Eventually.of_forall fun t => P.miss_limit t.toNNReal
  have hR : P.Reachable := ⟨A,hA⟩
  refine ((ENNReal.tendsto_toReal hR.finite).comp hl).congr' ?_
  filter_upwards [hR.eventually] with B hB
  rw [Function.comp_apply,hB.mean,ENNReal.toReal_ofReal (hB.nonneg _)]

theorem Feasible.meanTime_le (h : P.Feasible A) : P.meanTime ≤ P.cost A [] := by
  have hr : P.Reachable := ⟨A,h⟩
  apply le_of_tendsto hr.cost_limit
  filter_upwards [eventually_ge_atTop A] with B hB
  exact h.cost_mono hB (fun _ => id) []

theorem Reachable.early (h : P.Reachable) (t : ℝ≥0) {z : ℝ} (hz : 0 ≤ z) :
    clocks t {ω | P.arrived ω} ≤
      ENNReal.ofReal (exp ((exp z - 1)*t - z * P.meanTime)) := by
  apply le_of_tendsto (P.hit_limit t)
  filter_upwards [h.eventually] with B hB
  exact (hB.early t hz).trans (ENNReal.ofReal_le_ofReal (exp_monotone
    (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left hB.meanTime_le hz))))

theorem Reachable.late (h : P.Reachable) (t : ℝ≥0) {z : ℝ} (hz : z ≤ 0) :
    clocks t {ω | ¬P.arrived ω} ≤
      ENNReal.ofReal (exp ((exp z - 1)*t - z * P.meanTime)) := by
  have hl := ENNReal.tendsto_ofReal
    ((h.cost_limit.const_mul z).const_sub ((exp z - 1)*t)).rexp
  apply le_of_tendsto_of_tendsto (P.miss_limit t) hl
  filter_upwards [h.eventually] with B hB
  exact hB.late t hz

theorem Reachable.early_tail (h : P.Reachable) (t : ℝ≥0) {u : ℝ} (hu : 0 < u)
    (ht : t + u ≤ P.meanTime) :
    clocks t {ω | P.arrived ω} ≤ ENNReal.ofReal (exp (-(u^2) / (4*(P.meanTime+u)))) := by
  obtain ⟨z,hz,he⟩ := early_exponent t.coe_nonneg hu ht
  exact (h.early t hz).trans (ENNReal.ofReal_le_ofReal (exp_monotone he))

theorem Reachable.late_tail (h : P.Reachable) (t : ℝ≥0) {u : ℝ} (hu : 0 < u)
    (ht : P.meanTime + u ≤ t) :
    clocks t {ω | ¬P.arrived ω} ≤ ENNReal.ofReal (exp (-(u^2) / (4*(P.meanTime+u)))) := by
  obtain ⟨z,hz,he⟩ := late_exponent P.meanTime_nonneg hu ht
  exact (h.late t hz).trans (ENNReal.ofReal_le_ofReal (exp_monotone he))

theorem meanTime_le_of_word {w : History} (hw : P.hit w) : P.meanTime ≤ w.length := by
  let A := insert 0 w.toFinset
  have ha : ∀ i ∈ w, i ∈ A := fun _ hi => Finset.mem_insert_of_mem (List.mem_toFinset.mpr hi)
  have h : P.Feasible A := ⟨Finset.insert_nonempty _ _,w,ha,hw⟩
  exact h.meanTime_le.trans (P.cost_le A [] w ha hw)

theorem reachable_of_word {w : History} (hw : P.hit w) : P.Reachable := by
  refine ⟨insert 0 w.toFinset,Finset.insert_nonempty _ _,w,?_,hw⟩
  exact fun _ hi => Finset.mem_insert_of_mem (List.mem_toFinset.mpr hi)

theorem meanTime_mono {Q : Target} (h : P.Reachable) (hp : ∀ r, P.hit r → Q.hit r) :
    Q.meanTime ≤ P.meanTime := by
  apply ge_of_tendsto h.cost_limit
  filter_upwards [h.eventually] with B hB
  obtain ⟨w,hw,he⟩ := hB.2
  have hQ : Q.Feasible B := ⟨hB.1,w,hw,hp _ he⟩
  exact hQ.meanTime_le.trans (hB.cost_mono (Finset.Subset.refl _) hp [])

end Target
end
end KPZ
