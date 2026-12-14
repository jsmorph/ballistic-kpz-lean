module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

namespace Trials

open scoped Classical

variable {Ω ι : Type} [LinearOrder ι] {G L : ι → Set Ω}

private theorem exists_rank (s : Finset ι) {r : ℕ} (hr : r < s.card) :
    ∃ i ∈ s, (s.filter (· < i)).card = r := by
  induction r generalizing s with
  | zero =>
    obtain ⟨i,hi,hmin⟩ := s.exists_min_image id (Finset.card_pos.mp hr)
    refine ⟨i,hi,Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_)⟩
    exact fun j hj => not_lt.mpr (hmin j hj)
  | succ r ih =>
    obtain ⟨i,hi,hmin⟩ := s.exists_min_image id (Finset.card_pos.mp (by omega))
    obtain ⟨j,hj,hcount⟩ := ih (s.erase i) (by rw [Finset.card_erase_of_mem hi]; omega)
    have hij : i < j :=
      lt_of_le_of_ne (hmin j (Finset.mem_erase.mp hj).2) (Finset.mem_erase.mp hj).1.symm
    refine ⟨j,(Finset.mem_erase.mp hj).2,?_⟩
    conv_lhs => rw [← Finset.insert_erase hi,Finset.filter_insert,ite_eq_left hij]
    rw [Finset.card_insert_of_notMem, hcount]
    simp

variable [Fintype ι]

def total (L : ι → Set Ω) (ω : Ω) : ℕ :=
  (Finset.univ.filter (fun i => ω ∈ L i)).card

/-- Success at the current radius after all earlier tests failed. -/
def first (G : ι → Set Ω) (i : ι) : Set Ω :=
  G i ∩ {ω | ∀ j < i, ω ∉ G j}

/-- An opportunity before the first success. -/
def wait (G L : ι → Set Ω) (i : ι) : Set Ω :=
  L i ∩ {ω | ∀ j ≤ i, ω ∉ G j}

def before (L : ι → Set Ω) (i : ι) (ω : Ω) : ℕ :=
  ((Finset.univ.filter (fun j => ω ∈ L j)).filter (· < i)).card

variable [MeasurableSpace Ω] {μ : Measure Ω}

omit [LinearOrder ι] in
theorem measurable_total (hL : ∀ i, MeasurableSet (L i)) : Measurable (total L) := by
  unfold total
  simp only [Finset.card_filter]
  exact Finset.measurable_sum _ fun i _ => Measurable.ite (hL i) measurable_const measurable_const

theorem measurable_first (hG : ∀ i, MeasurableSet (G i)) (i : ι) :
    MeasurableSet (first G i) := by
  refine (hG i).inter (measurableSet_setOfPred.mpr <| Measurable.forall fun j =>
    Measurable.forall fun _ => ?_)
  exact measurableSet_setOfPred.mp (hG j).compl

theorem measurable_wait (hG : ∀ i, MeasurableSet (G i)) (hL : ∀ i, MeasurableSet (L i))
    (i : ι) : MeasurableSet (wait G L i) := by
  refine (hL i).inter (measurableSet_setOfPred.mpr <| Measurable.forall fun j =>
    Measurable.forall fun _ => ?_)
  exact measurableSet_setOfPred.mp (hG j).compl

theorem measurable_before (hL : ∀ i, MeasurableSet (L i)) (i : ι) :
    Measurable (before L i) := by
  unfold before
  simp only [Finset.filter_filter, Finset.card_filter]
  refine Finset.measurable_sum _ fun j _ => Measurable.ite ?_ measurable_const measurable_const
  exact (hL j).inter (measurableSet_setOfPred.mpr measurable_const)

omit [MeasurableSpace Ω] [Fintype ι] in
theorem first_disjoint : Pairwise (Function.onFun Disjoint (first G)) := by
  intro i j hij
  refine Set.disjoint_left.mpr fun ω hi hj => ?_
  rcases lt_or_gt_of_ne hij with h|h
  · exact hj.2 i h hi.1
  · exact hi.2 j h hj.1

omit [MeasurableSpace Ω] in
theorem before_eq_of_first {i : ι} {ω : Ω} (h : ω ∈ first G i) :
    before (wait G L) i ω = total (wait G L) ω := by
  unfold before total
  rw [Finset.filter_eq_self.mpr]
  intro j hj
  exact lt_of_not_ge fun hij => (Finset.mem_filter.mp hj).2.2 i hij h.1

variable [IsFiniteMeasure μ] {U : Set Ω} {A : ℝ}

/-- The mass comparison after a change that makes the current test succeed
while preserving the preceding tests. -/
def Forcing (μ : Measure Ω) (G L : ι → Set Ω) (U : Set Ω) (A : ℝ) : Prop :=
  ∀ i r, μ.real (U ∩ wait G L i ∩ {ω | before (wait G L) i ω = r}) ≤
    A * μ.real (first G i ∩ {ω | before (wait G L) i ω = r})

private theorem count_step (hG : ∀ i, MeasurableSet (G i)) (hL : ∀ i, MeasurableSet (L i))
    (hA : 0 ≤ A) (hf : Forcing μ G L U A) (r : ℕ) :
    μ.real {ω | r+1 ≤ total (wait G L) ω} ≤ μ.real Uᶜ +
      A * (μ.real {ω | r ≤ total (wait G L) ω} -
        μ.real {ω | r+1 ≤ total (wait G L) ω}) := by
  let W := wait G L
  let E := fun k => {ω | k ≤ total W ω}
  let S := fun i => {ω | before W i ω = r}
  let I := fun i => U ∩ W i ∩ S i
  let O := fun i => first G i ∩ S i
  have hW := measurable_wait hG hL
  have hE : MeasurableSet (E (r+1)) := measurableSet_le measurable_const (measurable_total hW)
  have hO (i) : MeasurableSet (O i) :=
    (measurable_first hG i).inter (measurableSet_eq_fun (measurable_before hW i) measurable_const)
  have hsub : E (r+1) ⊆ E r := fun _ h => Nat.le_trans (Nat.le_succ r) h
  have hcover : E (r+1) ⊆ Uᶜ ∪ ⋃ i, I i := by
    intro ω hω
    by_cases hU : ω ∈ U
    · obtain ⟨i,hi,hr⟩ := exists_rank (Finset.univ.filter (fun i => ω ∈ W i)) hω
      exact .inr (Set.mem_iUnion.mpr ⟨i,⟨hU,(Finset.mem_filter.mp hi).2⟩,hr⟩)
    · exact .inl hU
  have hout : (⋃ i, O i) ⊆ E r \ E (r+1) := by
    intro ω hω
    obtain ⟨i,hi,hr⟩ := Set.mem_iUnion.mp hω
    have heq : total W ω = r := (before_eq_of_first hi).symm.trans hr
    simp [E,heq]
  have hdis : Pairwise (Function.onFun Disjoint O) := by
    intro i j hij
    exact (first_disjoint hij).mono Set.inter_subset_left Set.inter_subset_left
  refine (measureReal_mono hcover).trans ((measureReal_union_le _ _).trans ?_)
  apply add_le_add le_rfl
  refine (measureReal_iUnion_fintype_le I).trans ((Finset.sum_le_sum (fun i _ => hf i r)).trans ?_)
  change (∑ i, A * μ.real (O i)) ≤ A * (μ.real (E r) - μ.real (E (r+1)))
  rw [← Finset.mul_sum, ← measureReal_iUnion_fintype hdis hO, ← measureReal_sdiff hsub hE]
  exact mul_le_mul_of_nonneg_left (measureReal_mono hout) hA

/-- Geometric decay of the probability of accumulating opportunities before success.
The exceptional mass is paid once, independently of the list length. -/
theorem count_tail (hG : ∀ i, MeasurableSet (G i)) (hL : ∀ i, MeasurableSet (L i))
    (hA : 0 ≤ A) (hf : Forcing μ G L U A) (r : ℕ) :
    μ.real {ω | r ≤ total (wait G L) ω} ≤
      μ.real Uᶜ + (A / (1+A))^r * μ.real Set.univ := by
  induction r with
  | zero => simp [measureReal_nonneg]
  | succ r ih =>
    have hs := count_step hG hL hA hf r
    rw [pow_succ, mul_right_comm, mul_div_assoc', add_div' _ _ _ (by positivity : 1+A ≠ 0)]
    apply (le_div_iff₀ (by positivity : 0 < 1+A)).mpr
    linarith [mul_le_mul_of_nonneg_left ih hA]

def failure (G : ι → Set Ω) : Set Ω := {ω | ∀ i, ω ∉ G i}

omit [MeasurableSpace Ω] in
theorem failure_total {ω : Ω} (h : ω ∈ failure G) : total (wait G L) ω = total L ω := by
  have hi (i : ι) : ω ∈ wait G L i ↔ ω ∈ L i := ⟨And.left, fun hi => ⟨hi, fun j _ => h j⟩⟩
  simp only [total, hi]

omit [MeasurableSpace Ω] in
theorem failure_eq (G : ι → Set Ω) : failure G = (⋃ i, first G i)ᶜ := by
  ext ω
  constructor
  · intro h hs
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hs
    exact h i hi.1
  · intro h j hj
    let S := Finset.univ.filter (fun i => ω ∈ G i)
    obtain ⟨i,hi,hmin⟩ := S.exists_min_image id ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
    exact h (Set.mem_iUnion.mpr ⟨i,(Finset.mem_filter.mp hi).2,
      fun l hl hl' => hl.not_ge (hmin l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl'⟩))⟩)

theorem failure_bound (hG : ∀ i, MeasurableSet (G i)) (hL : ∀ i, MeasurableSet (L i))
    (hA : 0 ≤ A) (hf : Forcing μ G L U A) (r : ℕ) :
    μ.real (failure G) ≤
      μ.real Uᶜ + (A / (1+A))^r * μ.real Set.univ + μ.real {ω | total L ω < r} := by
  have hs : failure G ⊆ {ω | r ≤ total (wait G L) ω} ∪ {ω | total L ω < r} := by
    intro ω hω
    change r ≤ total (wait G L) ω ∨ total L ω < r
    rw [failure_total hω]
    exact le_or_gt _ _
  exact (measureReal_mono hs).trans ((measureReal_union_le _ _).trans
    (add_le_add (count_tail hG hL hA hf r) le_rfl))

end Trials

end Response

end
end KPZ
