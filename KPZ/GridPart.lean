module

public import KPZ.Grid

@[expose] public section

namespace KPZ

open MeasureTheory Filter ProbabilityTheory
open scoped NNReal Witness
noncomputable section

variable {H m n k : ℕ}

def part (m n : ℕ) (ω : Fin H → Slice) (i : Fin n) : Slice :=
  if h : m + i.val < H then ω ⟨m+i.val,h⟩ else fun _ => []

theorem part_apply (h : m+n ≤ H) (ω : Fin H → Slice) (i : Fin n) :
    part m n ω i = ω ⟨m+i.val,by omega⟩ := by
  simp [part,show m+i.val < H by omega]

@[fun_prop] theorem measurable_part (m n : ℕ) :
    Measurable (part (H := H) m n) := by
  apply Measurable.of_eval
  intro i
  by_cases h : m+i.val < H
  · simp only [part,dite_eq_left h]
    exact measurable_pi_apply _
  · simp only [part,dite_eq_right h]
    exact measurable_const

theorem part_grid (τ : ℝ≥0) (h : m+n ≤ H) :
    MeasurePreserving (part m n) (grid τ H) (grid τ n) := by
  let j : Fin n → Fin H := fun i => ⟨m+i.val,by omega⟩
  have hj : Function.Injective j := by
    intro i k he
    have := congrArg Fin.val he
    simp [j] at this
    exact Fin.ext this
  have hi : iIndepFun (fun i (ω : Fin H → Slice) => ω i) (grid τ H) :=
    iIndepFun_pi (μ := fun _ => clocks τ) (X := fun _ => id) (fun _ => aemeasurable_id)
  have hp := (hi.precomp hj).map_fun_eq_pi_map
    (fun i => (grid_eval τ (j i)).measurable.aemeasurable)
  refine ⟨measurable_part _ _,?_⟩
  rw [show (part m n : (Fin H → Slice) → Fin n → Slice) =
    fun ω i => ω (j i) from funext fun ω => funext fun i => part_apply h ω i]
  rw [hp]
  exact congrArg Measure.pi (funext fun i => (grid_eval τ (j i)).map_eq)

theorem part_append (h : m+n ≤ H) (ω : Fin H → Slice) (ν : Fin k → Slice) :
    part m n (Fin.append ω ν) = part m n ω := by
  funext i
  rw [part_apply (show m+n ≤ H+k by omega), part_apply h]
  exact Fin.append_left ω ν ⟨m+i.val,by omega⟩

theorem part_start (ω : Fin m → Slice) (ν : Fin n → Slice) :
    part 0 m (Fin.append ω ν) = ω := by
  funext i
  rw [part_apply (by omega)]
  simp only [zero_add]
  exact Fin.append_left ω ν i

theorem part_end (ω : Fin m → Slice) (ν : Fin n → Slice) :
    part m n (Fin.append ω ν) = ν := by
  funext i
  rw [part_apply (by omega)]
  exact Fin.append_right ω ν i

theorem part_self (ω : Fin n → Slice) : part 0 n ω = ω := by
  funext i
  rw [part_apply (by omega)]
  simp

theorem part_add (h : m+n+k ≤ H) (ω : Fin H → Slice) :
    part m (n+k) ω = Fin.append (part m n ω) (part (m+n) k ω) := by
  conv_lhs => rw [← Fin.append_castAdd_natAdd (f := part m (n+k) ω)]
  congr 1
  · funext i
    rw [part_apply (by omega),part_apply (by omega)]
    simp [add_assoc]

theorem slices_part (h : m+n ≤ H) (ω : Fin H → Slice) (B : Box) :
    slices (part m n ω) B = ((slices ω B).drop m).take n := by
  apply List.ext_getElem
  · simp only [slices_length,List.length_take,List.length_drop]
    omega
  · intro i hi hj
    simp [slices,part_apply h]

theorem split_grid (τ : ℝ≥0) (m n : ℕ) :
    MeasurePreserving (fun ω => (part 0 m ω, part m n ω))
      (grid τ (m+n)) ((grid τ m).prod (grid τ n)) := by
  refine ⟨by fun_prop,?_⟩
  rw [← (append_grid τ m n).map_eq,Measure.map_map (by fun_prop) (append_grid τ m n).measurable]
  simp [Function.comp_def,part_start,part_end]

end
end KPZ
