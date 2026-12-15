module

public import KPZ.Response.ReadClocks

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

variable {B : Box}

def Sparse (u : B → ℕ) : Prop :=
  ∀ i, u i ≠ 0 → u i = 1 ∧ ∀ j, u j ≠ 0 → j = i

private theorem sparse_of_length {ω : Slice} (hc : Consistent ω) (hl : (ω B).length ≤ 1) :
    Sparse (fun i : B => (ω {i.val}).length) := by
  have hx (i : B) : ω {i.val} = restrict {i.val} (ω B) :=
    (hc _ _ (Finset.singleton_subset_iff.mpr i.property)).symm
  intro i hi
  cases he : ω B with
  | nil => simp [hx,he,restrict] at hi
  | cons a l =>
    rw [he,List.length_cons] at hl
    have hu := List.length_eq_zero_iff.mp (show l.length = 0 by omega)
    subst l
    simp [hx,he,restrict] at hi
    subst a
    refine ⟨by simp [hx,he,restrict],fun j hj => ?_⟩
    simp [hx,he,restrict] at hj
    exact hj.symm

theorem atom_mono {u v : B → ℕ} (h : u ≤ v) (hv : Sparse v) :
    (atom B u).Sublist (atom B v) := by
  by_cases hu : ∃ i, u i ≠ 0
  · have hv' : ∃ i, v i ≠ 0 := ⟨hu.choose,Nat.ne_zero_of_lt (lt_of_lt_of_le
      (Nat.pos_of_ne_zero hu.choose_spec) (h _))⟩
    have he := (hv hv'.choose hv'.choose_spec).2 hu.choose
      (Nat.ne_zero_of_lt (lt_of_lt_of_le (Nat.pos_of_ne_zero hu.choose_spec) (h _)))
    rw [atom,atom,dite_eq_left hu,dite_eq_left hv',he]
  rw [atom,dite_eq_right hu]
  exact List.nil_sublist _

theorem atom_add {u v : B → ℕ} (h : Sparse (u + v)) :
    atom B (u + v) = atom B u ++ atom B v := by
  have hz : u = 0 ∨ v = 0 := by
    by_cases hu : u = 0
    · exact Or.inl hu
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
    change u i ≠ 0 at hi
    have h₁ := h i (by rw [Pi.add_apply]; omega)
    refine Or.inr (funext fun j => ?_)
    change v j = 0
    by_contra hj
    have he := h₁.2 j (by rw [Pi.add_apply]; omega)
    subst j
    have ht := h₁.1
    rw [Pi.add_apply] at ht
    omega
  rcases hz with rfl|rfl <;> simp [atom]

def cell (y : Input) (m : ℤ) (B : Box) (n : ℕ) (j : Fin (2^n)) (i : B) :=
  y (m,i.val) n j

theorem sparse_cells (m : ℤ) (B : Box) :
    ∀ᵐ y ∂law, ∀ᶠ n in atTop, ∀ j, Sparse (cell y m B n j) := by
  rw [← observe_law.map_eq]
  refine (ae_map_iff measurable_observe.aemeasurable ?_).mpr ?_
  · simp only [eventually_atTop,Set.ofPred_exists,Set.ofPred_forall]
    refine MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun n =>
      MeasurableSet.iInter fun _ => MeasurableSet.iInter fun j => ?_
    have hm : Measurable (fun y => cell y m B n j) := by unfold cell; fun_prop
    exact hm (Set.to_countable {v : B → ℕ | Sparse v}).measurableSet
  · have hh (n : ℕ) (j : Fin (2^n)) :=
      (bin_law n (m,j)).quasiMeasurePreserving.ae (clocks_consistent _)
    filter_upwards [fine m B,ae_all_iff.mpr fun n => ae_all_iff.mpr (hh n)] with ξ h he
    filter_upwards [h] with n h j
    exact sparse_of_length (he n j) (h j)

structure Regular (y : Input) : Prop where
  merge : ∀ n i, y i n = Coordinates.merge n (y i (n+1))
  sparse : ∀ m B, ∀ᶠ n in atTop, ∀ j, Sparse (cell y m B n j)

theorem regular : ∀ᵐ y ∂law, Regular y := by
  filter_upwards [ae_all_iff.mpr fun n => ae_all_iff.mpr (input_merge n),
    ae_all_iff.mpr fun m => ae_all_iff.mpr (sparse_cells m)] with _ h₁ h₂
  exact ⟨h₁,h₂⟩

end Coordinates

end Response

end
end KPZ
