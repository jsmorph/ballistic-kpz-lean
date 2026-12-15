module

public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FunProp

@[expose] public section

namespace KPZ.Interpolation

open MeasureTheory Filter Topology
open scoped ENNReal NNReal
noncomputable section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def line (x : ℝ) (f : ℤ → E) : E :=
  (1-Int.fract x) • f ⌊x⌋ + Int.fract x • f (⌊x⌋+1)

@[simp] theorem line_int (i : ℤ) (f : ℤ → E) : line (i:ℝ) f = f i := by
  simp [line]

def Corner (x : ℝ) (i : ℤ) := i = ⌊x⌋ ∨ i = ⌊x⌋+1

theorem Corner.close {x : ℝ} {i : ℤ} (h : Corner x i) : |(i:ℝ)-x| ≤ 1 := by
  rcases h with rfl|rfl <;> rw [abs_le] <;> push_cast <;>
    constructor <;> linarith [Int.floor_le x,Int.lt_floor_add_one x]

theorem local_line {x : ℝ} {i : ℤ} (h : (i:ℝ)-1 < x) (k : x < (i:ℝ)+1)
    (f : ℤ → ℝ) :
    line x f = f i + max (x-i) 0 * (f (i+1)-f i) + max ((i:ℝ)-x) 0 * (f (i-1)-f i) := by
  unfold line
  rw [← Int.self_sub_floor]
  rcases le_or_gt (i:ℝ) x with hi|hi
  · rw [Int.floor_eq_iff.mpr ⟨hi,k⟩,max_eq_left (sub_nonneg.mpr hi),
      max_eq_right (sub_nonpos.mpr hi),smul_eq_mul,smul_eq_mul]
    ring
  have he : ⌊x⌋ = i-1 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
  rw [he,sub_add_cancel,max_eq_right (sub_nonpos.mpr hi.le),max_eq_left (sub_nonneg.mpr hi.le),
    smul_eq_mul,smul_eq_mul,Int.cast_sub,Int.cast_one]
  ring

theorem continuous_line {X : Type*} [TopologicalSpace X] {z : X → ℝ}
    (hz : Continuous z) {f : ℤ → X → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous (fun t => line (z t) (fun i => f i t)) := by
  rw [continuous_iff_continuousAt]
  intro a
  let i := ⌊z a⌋
  have h : (i:ℝ)-1 < z a := by unfold i; linarith [Int.floor_le (z a)]
  have k : z a < (i:ℝ)+1 := Int.lt_floor_add_one _
  have hc : Continuous (fun t => f i t + max (z t-i) 0 * (f (i+1) t-f i t) +
      max ((i:ℝ)-z t) 0 * (f (i-1) t-f i t)) := by fun_prop
  apply hc.continuousAt.congr
  filter_upwards [hz.continuousAt (Ioo_mem_nhds h k)] with t ht
  exact (local_line ht.1 ht.2 (fun i => f i t)).symm

variable {Ω : Type*}

theorem line_apply (x : ℝ) (f : ℤ → Ω → ℝ) (ω : Ω) :
    line x f ω = line x (fun i => f i ω) := rfl

@[fun_prop] theorem measurable_line [MeasurableSpace Ω] (x : ℝ) {f : ℤ → Ω → ℝ}
    (hf : ∀ i, Measurable (f i)) : Measurable (line x f) := by
  unfold line
  exact ((hf _).const_smul _).add ((hf _).const_smul _)

end
end KPZ.Interpolation
