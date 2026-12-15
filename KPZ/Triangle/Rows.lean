module

public import KPZ.Triangle.Arm

@[expose] public section

namespace KPZ.Triangle

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open Set
variable {i j k m n : ℕ} {u v : ℝ}

theorem measurable_ordered (m : ℕ) (u : ℝ) : MeasurableSet (Ordered m u) := by
  have h : Ordered m u = {x : Row m | (∀ i j, i ≤ j → x i ≤ x j) ∧ ∀ i, x i ∈ Icc 0 u} := by
    ext x
    exact ⟨fun h => ⟨fun _ _ hi => h.1 hi,h.2⟩,fun h => ⟨fun i j => h.1 _ _,h.2⟩⟩
  rw [h]
  simp only [Set.ofPred_and,Set.ofPred_forall]
  exact (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter
    fun _ => measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j)).inter
    (MeasurableSet.iInter fun i => measurable_pi_apply i measurableSet_Icc)

theorem measurable_same (u : ℝ) (x : Row m) : MeasurableSet (Same u x) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

theorem measurable_short (y : Row (m+1)) : MeasurableSet (Short y) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

theorem same_interval {x y : Row (m+1)} (hx : x ∈ Ordered (m+1) u) :
    y ∈ Same u x ↔ (∀ i, x i ≤ y i ∧ y i ≤ u) ∧ (∀ i : Fin m, y i.castSucc ≤ x i.succ) := by
  rw [Same,mem_univ_pi]
  constructor
  · intro h
    have hi (i : Fin m) : y i.castSucc ≤ x i.succ := by
      have hh := (h i.castSucc).2
      rwa [Fin.succ_castSucc,Fin.snoc_castSucc] at hh
    refine ⟨fun i => ⟨(h i).1,?_⟩,hi⟩
    refine Fin.lastCases ?_ (fun i => (hi i).trans (hx.2 _).2) i
    simpa only [Fin.succ_last,Fin.snoc_last] using (h (Fin.last m)).2
  rintro ⟨h,hi⟩ i
  refine ⟨(h i).1,?_⟩
  induction i using Fin.lastCases with
  | last => simpa only [Fin.succ_last,Fin.snoc_last] using (h (Fin.last m)).2
  | cast i => simpa only [Fin.succ_castSucc,Fin.snoc_castSucc] using hi i

theorem ordered_same {x y : Row m} (hx : x ∈ Ordered m u) (hy : y ∈ Same u x) :
    y ∈ Ordered m u := by
  cases m with
  | zero => exact ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ m =>
    obtain ⟨h₁,h₂⟩ := (same_interval hx).mp hy
    exact ⟨Fin.monotone_iff_le_succ.mpr (fun i => (h₂ i).trans (h₁ _).1),
      fun i => ⟨(hx.2 i).1.trans (h₁ i).1,(h₁ i).2⟩⟩

theorem ordered_short {y : Row (m+1)} {z : Row m}
    (hy : y ∈ Ordered (m+1) u) (hz : z ∈ Short y) : z ∈ Ordered m u := by
  rw [Short,mem_univ_pi] at hz
  refine ⟨?_,fun i => ⟨(hy.2 _).1.trans (hz i).1,(hz i).2.trans (hy.2 _).2⟩⟩
  cases m with
  | zero => exact fun i => Fin.elim0 i
  | succ m =>
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    have h := (hz i.castSucc).2
    rw [Fin.succ_castSucc] at h
    exact h.trans (hz i.succ).1

end
end KPZ.Triangle
