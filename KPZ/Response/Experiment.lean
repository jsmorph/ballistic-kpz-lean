module

public import KPZ.Response.Rightmost
public import KPZ.Response.FlatStep

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

structure Prizes where
  indices : Finset ℤ
  nonempty : indices.Nonempty
  site : ℤ → ℤ
  reward : ℤ → ℝ

namespace Prizes

def free (J : Prizes) := pricedMax (flatLevel ∘ J.site) J.indices J.nonempty J.reward

def terminal (J : Prizes) (z : ℤ) (ω : Slice) : Prop :=
  ∃ i ∈ J.indices, flatLevel (J.site i) ω + J.reward i = J.free ω ∧ FreeEnd (J.site i) z ω

def lastTerminal (J : Prizes) (z : ℤ) (ω : Slice) : Prop :=
  J.terminal z ω ∧ ∀ w, J.terminal w ω → w ≤ z

@[fun_prop] theorem measurable_free (J : Prizes) : Measurable J.free :=
  pricedMax_measurable (fun _ => measurable_flatLevel _) J.nonempty _

theorem terminal_measurable (J : Prizes) (z : ℤ) : MeasurableSet {ω | J.terminal z ω} := by
  simp only [terminal,Set.ofPred_exists,Set.ofPred_and]
  exact MeasurableSet.iUnion fun _ => (MeasurableSet.const _).inter
    ((measurableSet_eq_fun ((measurable_flatLevel _).add measurable_const)
      J.measurable_free).inter (freeEnd_measurable _ _))

theorem lastTerminal_measurable (J : Prizes) (z : ℤ) :
    MeasurableSet {ω | J.lastTerminal z ω} := by
  simp only [lastTerminal,Set.ofPred_and,Set.ofPred_forall,imp_iff_or_not,Set.ofPred_or]
  exact (J.terminal_measurable z).inter (MeasurableSet.iInter fun _ =>
    (MeasurableSet.const _).union (J.terminal_measurable _).compl)

end Prizes

/-- Representation of the right list.  A single site carries reward zero. -/
structure RightList where
  Data : Type
  prizes : Data → Prizes

abbrev singletonRight : RightList :=
  ⟨ℤ,fun x => ⟨{x},Finset.singleton_nonempty _,id,fun _ => 0⟩⟩

abbrev arbitraryRight : RightList := ⟨Prizes,id⟩

structure Experiment (κ : RightList := singletonRight) where
  indices : Finset ℤ
  nonempty : indices.Nonempty
  site : ℤ → ℤ
  reward : ℤ → ℝ
  right : κ.Data

abbrev PairLists := Experiment arbitraryRight

def PairLists.of (A B : Prizes) : PairLists := ⟨A.indices,A.nonempty,A.site,A.reward,B⟩

namespace Experiment

variable {κ : RightList}

def A (e : Experiment κ) : Prizes := ⟨e.indices,e.nonempty,e.site,e.reward⟩

def B (e : Experiment κ) : Prizes := κ.prizes e.right

@[simp] theorem free_B (e : Experiment) : e.B.free = flatLevel e.right := by
  funext ω
  simp [B,Prizes.free,pricedMax,singletonRight]

def pair (x y : ℤ) : Experiment :=
  ⟨{x},Finset.singleton_nonempty x,id,fun _ => 0,y⟩

def Admissible (e : Experiment) (R : ℕ) (g : ℝ) : Prop :=
  e.right ∈ window 0 R ∧ ∀ i ∈ e.indices,
    e.site i ∈ window 0 R ∧ g ≤ (e.right:ℝ) - e.site i

def left (e : Experiment κ) :=
  pricedMax (flatLevel ∘ e.site) e.indices e.nonempty e.reward

def shifted (e : Experiment κ) :=
  pricedMax (fun i => flatLevel (e.site i - 1)) e.indices e.nonempty e.reward

/-- Half the change in the second moment upon moving the left list one site left. -/
def response (e : Experiment κ) (N : ℝ≥0) : ℝ :=
  ((∫ ω, (e.shifted ω - e.B.free ω)^2 ∂clocks N) -
    (∫ ω, (e.left ω - e.B.free ω)^2 ∂clocks N)) / 2

def Merged (e : Experiment κ) (ω : Slice) : Prop :=
  ∃ z, e.A.lastTerminal z ω ∧ e.B.lastTerminal z ω

/-- Probability that the rightmost optimizers have the same terminal site. -/
def merger (e : Experiment κ) (N : ℝ≥0) :=
  (clocks N).real {ω | e.Merged ω}

variable {e : Experiment} {R : ℕ} {g : ℝ} {ω : Slice}

@[fun_prop] theorem measurable_left (e : Experiment κ) : Measurable e.left :=
  pricedMax_measurable (fun i => measurable_flatLevel (e.site i)) e.nonempty _

@[fun_prop] theorem measurable_shifted (e : Experiment κ) : Measurable e.shifted :=
  pricedMax_measurable (fun i => measurable_flatLevel (e.site i - 1)) e.nonempty _

theorem merged_measurable (e : Experiment κ) : MeasurableSet {ω | e.Merged ω} := by
  simp only [Merged,Set.ofPred_exists,Set.ofPred_and]
  exact MeasurableSet.iUnion fun _ =>
    (e.A.lastTerminal_measurable _).inter (e.B.lastTerminal_measurable _)

theorem merged_of_common (he : e.Admissible R g) (h : CommonEnd R ω) : e.Merged ω := by
  obtain ⟨z,hz⟩ := h
  refine ⟨z,⟨?_,?_⟩,?_⟩
  · obtain ⟨i,hi,hs⟩ := Finset.exists_mem_eq_sup' e.nonempty
      (fun i => flatLevel (e.site i) ω + e.reward i)
    exact ⟨i,hi,hs.symm,(hz _ (he.2 i hi).1).1⟩
  · rintro w ⟨i,hi,_,hw⟩
    exact (hz _ (he.2 i hi).1).2 _ hw
  · simpa [Prizes.lastTerminal,Prizes.terminal,Prizes.free,pricedMax,B,singletonRight,LastEnd] using hz _ he.1

theorem merger_one (e : Experiment κ) (N : ℝ≥0) : e.merger N ≤ 1 :=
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
  rw [response,free_B,flatStep,flatSecond,← integral_preserving (relabel_clocks (Equiv.addRight 1) N) hm]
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
