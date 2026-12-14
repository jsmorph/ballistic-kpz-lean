module

public import KPZ.Response.Rightmost
public import KPZ.Response.FlatStep

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

/-- A priced left list and a zero-price singleton on the right. -/
structure Experiment where
  indices : Finset ℤ
  nonempty : indices.Nonempty
  site : ℤ → ℤ
  reward : ℤ → ℝ
  right : ℤ

namespace Experiment

def pair (x y : ℤ) : Experiment :=
  ⟨{x},Finset.singleton_nonempty x,id,fun _ => 0,y⟩

def Admissible (e : Experiment) (R : ℕ) (g : ℝ) : Prop :=
  e.right ∈ window 0 R ∧ ∀ i ∈ e.indices,
    e.site i ∈ window 0 R ∧ g ≤ (e.right:ℝ) - e.site i

def left (e : Experiment) :=
  pricedMax (flatLevel ∘ e.site) e.indices e.nonempty e.reward

def shifted (e : Experiment) :=
  pricedMax (fun i => flatLevel (e.site i - 1)) e.indices e.nonempty e.reward

/-- Half the change in the second moment upon moving the left list one site left. -/
def response (e : Experiment) (N : ℝ≥0) : ℝ :=
  (flatSecond N e.shifted e.right - flatSecond N e.left e.right) / 2

def LeftEnd (e : Experiment) (z : ℤ) (ω : Slice) : Prop :=
  ∃ i ∈ e.indices, flatLevel (e.site i) ω + e.reward i = e.left ω ∧ FreeEnd (e.site i) z ω

def Merged (e : Experiment) (ω : Slice) : Prop :=
  ∃ z, LastEnd e.right z ω ∧ e.LeftEnd z ω ∧ ∀ w, e.LeftEnd w ω → w ≤ z

/-- Probability that the rightmost optimizers have the same terminal site. -/
def merger (e : Experiment) (N : ℝ≥0) :=
  (clocks N).real {ω | e.Merged ω}

variable {e : Experiment} {R : ℕ} {g : ℝ} {ω : Slice}

@[fun_prop] theorem measurable_left (e : Experiment) : Measurable e.left :=
  pricedMax_measurable (fun i => measurable_flatLevel (e.site i)) e.nonempty _

@[fun_prop] theorem measurable_shifted (e : Experiment) : Measurable e.shifted :=
  pricedMax_measurable (fun i => measurable_flatLevel (e.site i - 1)) e.nonempty _

theorem leftEnd_measurable (e : Experiment) (z : ℤ) : MeasurableSet {ω | e.LeftEnd z ω} := by
  simp only [LeftEnd,Set.ofPred_exists,Set.ofPred_and]
  exact MeasurableSet.iUnion fun _ => (MeasurableSet.const _).inter
    ((measurableSet_eq_fun ((measurable_flatLevel _).add measurable_const)
      e.measurable_left).inter (freeEnd_measurable _ _))

theorem merged_measurable (e : Experiment) : MeasurableSet {ω | e.Merged ω} := by
  simp only [Merged,Set.ofPred_exists,Set.ofPred_and,Set.ofPred_forall,imp_iff_or_not]
  refine MeasurableSet.iUnion fun z => (lastEnd_measurable _ _).inter
    ((e.leftEnd_measurable z).inter (MeasurableSet.iInter fun _ => ?_))
  simp only [Set.ofPred_or]
  exact (MeasurableSet.const _).union (e.leftEnd_measurable _).compl

theorem merged_of_common (he : e.Admissible R g) (h : CommonEnd R ω) : e.Merged ω := by
  obtain ⟨z,hz⟩ := h
  refine ⟨z,hz _ he.1,?_,?_⟩
  · obtain ⟨i,hi,hs⟩ := Finset.exists_mem_eq_sup' e.nonempty
      (fun i => flatLevel (e.site i) ω + e.reward i)
    exact ⟨i,hi,hs.symm,(hz _ (he.2 i hi).1).1⟩
  · rintro w ⟨i,hi,_,hw⟩
    exact (hz _ (he.2 i hi).1).2 _ hw

theorem merger_one (e : Experiment) (N : ℝ≥0) : e.merger N ≤ 1 :=
  (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

theorem merger_lower (he : e.Admissible R g) {N : ℝ≥0} {ε : ℝ}
    (h : (clocks N).real {ω | ¬CommonEnd R ω} ≤ ε) : 1 - ε ≤ e.merger N := by
  have h₁ := measureReal_mono (μ := clocks N)
    (s₁ := {ω | CommonEnd R ω}) (s₂ := {ω | e.Merged ω}) (fun _ => merged_of_common he)
  have h₂ : (clocks N).real {ω | ¬CommonEnd R ω} =
      1 - (clocks N).real {ω | CommonEnd R ω} :=
    probReal_compl_eq_one_sub (commonEnd_measurable R)
  unfold merger
  linarith

theorem response_eq (e : Experiment) (N : ℝ≥0) :
    e.response N = flatStep N e.left e.right / 2 := by
  have hm : Measurable (fun ω => (e.shifted ω - flatLevel e.right ω)^2) := by fun_prop
  have hs (ω : Slice) : e.shifted (relabel (Equiv.addRight 1) ω) = e.left ω := by
    simp [shifted,left,pricedMax,flatLevel,seed_shift]
  rw [response,flatStep,flatSecond,← integral_preserving (relabel_clocks (Equiv.addRight 1) N) hm]
  simp only [hs,flatSecond,flatLevel,seed_shift]

@[simp] theorem pair_left (x y : ℤ) : (pair x y).left = flatLevel x := by
  funext ω
  simp [pair,left,pricedMax]

theorem pair_admissible {x y : ℤ} (hy : y ∈ window 0 R) (hx : x ∈ window 0 R)
    (hg : g ≤ (y:ℝ) - x) : (pair x y).Admissible R g :=
  ⟨hy,by simpa [pair] using And.intro hx hg⟩

end Experiment

end Response

end
end KPZ
