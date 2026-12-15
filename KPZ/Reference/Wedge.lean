module

public import KPZ.Reference.TiltRows
public import KPZ.Reference.Point

@[expose] public section

namespace KPZ.Reference

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability

open Response (walk)
open Set

def splice (x y : Row) : Row := fun i => if 0 < i then x i else y i

@[fun_prop] theorem measurable_splice : Measurable (Function.uncurry splice) := by
  unfold Function.uncurry splice
  exact Measurable.of_eval fun i => Measurable.ite (MeasurableSet.const _)
    ((measurable_pi_apply _).comp measurable_fst) ((measurable_pi_apply _).comp measurable_snd)

theorem splice_law (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving (Function.uncurry splice) ((iid μ).prod (iid μ)) (iid μ) := by
  let f (i : ℤ) (w : ℝ × ℝ) := if 0 < i then w.1 else w.2
  have hf (i : ℤ) : MeasurePreserving (f i) (μ.prod μ) μ := by
    by_cases hi : 0 < i
    · simpa [f,hi] using (measurePreserving_fst (μ := μ) (ν := μ))
    simpa [f,hi] using (measurePreserving_snd (μ := μ) (ν := μ))
  have hs : MeasurePreserving (fun w : ℤ → ℝ × ℝ => fun i => f i (w i))
      (iid (μ.prod μ)) (iid μ) := by
    refine ⟨Measurable.of_eval fun i => (hf i).measurable.comp (measurable_pi_apply i),?_⟩
    have he := Measure.infinitePi_map_pi (fun _ : ℤ => μ.prod μ) (f := f)
      (fun i => (hf i).measurable)
    simp only [fun i => (hf i).map_eq] at he
    exact he
  exact hs.comp (pairing μ μ)

theorem walk_splice_right (x y : Row) {i : ℤ} (hi : 0 ≤ i) :
    walk i (splice x y) = walk i x := by
  have he (u : Row) : walk i u = ∑ j ∈ Finset.Ioc 0 i, u j := by
    simpa using Response.walk_sub hi u
  rw [he,he]
  exact Finset.sum_congr rfl fun j hj => ite_eq_left (Finset.mem_Ioc.mp hj).1

theorem walk_splice_left (x y : Row) {i : ℤ} (hi : i ≤ 0) :
    walk i (splice x y) = walk i y := by
  have he (u : Row) : -walk i u = ∑ j ∈ Finset.Ioc i 0, u j := by
    simpa using Response.walk_sub hi u
  rw [← neg_inj,he,he]
  exact Finset.sum_congr rfl fun j hj => ite_eq_right
    (not_lt.mpr (Finset.mem_Ioc.mp hj).2)

theorem ascend_mono_at {F G : Row} {j : ℤ} {z : Environment} (m : ℕ)
    (h : ∀ i ≤ j, F i ≤ G i) : ascend m F z j ≤ ascend m G z j := by
  induction m generalizing j with
  | zero => exact h _ le_rfl
  | succ m ih =>
    simp only [ascend,up,forward]
    gcongr
    · exact ih fun i hi => h i (by omega)
    exact ih h

def wedge (m : ℕ) (j : ℤ) (x y : Row) (z : Environment) :=
  height m (splice x y,z) j + 2*m

@[fun_prop] theorem measurable_wedge (m : ℕ) (j : ℤ) :
    Measurable (fun w : Row × State => wedge m j w.1 w.2.1 w.2.2) := by
  have h : Measurable (fun w : Row × State => splice w.1 w.2.1) :=
    measurable_splice.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  unfold wedge height
  fun_prop

theorem wedge_local (m : ℕ) (j : ℤ) (x x' y : Row) (z : Environment)
    (he : Set.EqOn x x' (Finset.Ioc 0 j : Finset ℤ)) :
    wedge m j x y z = wedge m j x' y z := by
  have hh (i : ℤ) (hi : i ≤ j) : profile (splice x y) 0 i = profile (splice x' y) 0 i := by
    unfold profile
    rcases le_total i 0 with h|h
    · rw [walk_splice_left _ _ h,walk_splice_left _ _ h]
    rw [walk_splice_right _ _ h,walk_splice_right _ _ h]
    have hu (u : Row) : walk i u = ∑ k ∈ Finset.Ioc 0 i, u k := by
      simpa using Response.walk_sub h u
    rw [hu,hu]
    exact congrArg (· + 0) (Finset.sum_congr rfl fun k hk =>
      he (Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hk).1,(Finset.mem_Ioc.mp hk).2.trans hi⟩))
  apply congrArg (· + 2*(m:ℝ))
  exact le_antisymm (ascend_mono_at m (fun i hi => (hh i hi).le))
    (ascend_mono_at m (fun i hi => (hh i hi).ge))

theorem wedge_bound (m : ℕ) (j : ℤ) (x y y' : Row) (z : Environment) :
    height m (x,z) j + 2*m ≤ max (wedge m j x y z) (wedge m j y' x z) := by
  obtain ⟨i,hi,he⟩ := point_max (profile x 0) z m j
  unfold height wedge
  rw [he]
  rcases le_total 0 i with h|h
  · apply le_max_of_le_left
    have hu := point_lower (profile (splice x y) 0) z hi
    simp only [profile,walk_splice_right _ _ h] at hu
    exact add_le_add_left hu _
  apply le_max_of_le_right
  have hu := point_lower (profile (splice y' x) 0) z hi
  simp only [profile,walk_splice_left _ _ h] at hu
  exact add_le_add_left hu _

end
end KPZ.Reference
