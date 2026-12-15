module

public import KPZ.SchurGram.Finite
public import PaperLib.Probability.RandomMatrixUniversality.GOEFredholm
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

namespace KPZ.Schur

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open Set Matrix Triangle
variable {n m : ℕ} {u : ℝ} {f : Fin n → ℝ → ℝ} {x : Row n}
open Laguerre
variable {d s : ℝ} {a : ℕ → ℕ → ℝ}

def cell (d : ℝ) (k : ℕ) := {x : ℝ | ⌊x/d⌋₊ = k}

theorem measurable_cell (d : ℝ) (k : ℕ) : MeasurableSet (cell d k) :=
  measurableSet_eq_fun ((measurable_id.div_const d).nat_floor) measurable_const

theorem cell_inter (hd : 0 < d) (k : ℕ) :
    cell d k ∩ Ici 0 = Ico (k*d) ((k+1)*d) := by
  ext x
  rw [cell,mem_inter_iff,mem_ofPred_eq,mem_Ici,mem_Ico]
  by_cases hx : 0 ≤ x
  · rw [and_iff_left hx,Nat.floor_eq_iff (div_nonneg hx hd.le),le_div_iff₀ hd,div_lt_iff₀ hd]
  exact iff_of_false (fun h => hx h.2) (fun h => hx ((by positivity : 0 ≤ (k:ℝ)*d).trans h.1))

theorem cell_volume (hd : 0 < d) (k : ℕ) :
    volume.restrict (Ioi (0:ℝ)) (cell d k) = ENNReal.ofReal d := by
  rw [Measure.restrict_congr_set Ioi_ae_eq_Ici,Measure.restrict_apply (measurable_cell _ _),
    cell_inter hd,Real.volume_Ico]
  congr 1
  ring

def stepF (d : ℝ) (i : Fin m) (x : ℝ) :=
  if ⌊x/d⌋₊ = m-1-i.val then (1:ℝ) else 0

def stepG (a : ℕ → ℕ → ℝ) (d : ℝ) (i : Fin m) (x : ℝ) :=
  if ⌊x/d⌋₊ < m then a i.val (m-1-⌊x/d⌋₊) / d else 0

theorem fg_product (a : ℕ → ℕ → ℝ) (d : ℝ) (i j : Fin m) (x : ℝ) :
    stepG a d i x * stepF d j x =
      (cell d (m-1-j.val)).indicator (fun _ => a i.val j.val / d) x := by
  by_cases h : ⌊x/d⌋₊ = m-1-j.val
  · rw [indicator_of_mem (show x ∈ cell d (m-1-j.val) from h),stepF,ite_eq_left h,mul_one,
      stepG,ite_eq_left (by omega : ⌊x/d⌋₊ < m),show m-1-⌊x/d⌋₊ = j.val by omega]
  rw [indicator_of_notMem (show x ∉ cell d (m-1-j.val) from h),stepF,ite_eq_right h,mul_zero]

theorem fg_integrable (hd : 0 < d) (a : ℕ → ℕ → ℝ) (i j : Fin m) :
    Integrable (fun x => stepG a d i x * stepF d j x) (volume.restrict (Ioi 0)) := by
  simp_rw [fg_product]
  rw [integrable_indicator_iff (measurable_cell _ _)]
  exact integrableOn_const (by rw [cell_volume hd]; finiteness)

theorem fg_integral (hd : 0 < d) (a : ℕ → ℕ → ℝ) (i j : Fin m) :
    (∫ x in Ioi 0, stepG a d i x * stepF d j x) = a i.val j.val := by
  simp_rw [fg_product]
  rw [integral_indicator_const _ (measurable_cell _ _),Measure.real,cell_volume hd,
    ENNReal.toReal_ofReal hd.le,smul_eq_mul,mul_div_cancel₀ _ hd.ne']

def stepKernel (m : ℕ) (a : ℕ → ℕ → ℝ) (d x y : ℝ) : ℝ :=
  if ⌊x/d⌋₊ < m ∧ ⌊y/d⌋₊ < m then a (m-1-⌊x/d⌋₊) (m-1-⌊y/d⌋₊) / d else 0

theorem step_sum (m : ℕ) (a : ℕ → ℕ → ℝ) (d x y : ℝ) :
    stepKernel m a d x y = ∑ i : Fin m, stepF d i x * stepG a d i y := by
  by_cases h : ⌊x/d⌋₊ < m
  · let j : Fin m := ⟨m-1-⌊x/d⌋₊,by omega⟩
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · have he : ⌊x/d⌋₊ = m-1-j.val := by unfold j;dsimp;omega
      simp only [stepKernel,h,true_and,stepF,ite_eq_left he,one_mul,stepG]
      rfl
    intro i _ hi
    have he : ⌊x/d⌋₊ ≠ m-1-i.val := by
      intro hi'
      exact hi (Fin.ext (by unfold j;dsimp;omega))
    rw [stepF,ite_eq_right he,zero_mul]
  simp only [stepKernel,h,false_and,↓reduceIte]
  symm
  exact Finset.sum_eq_zero fun i _ => by
    rw [stepF,ite_eq_right (by omega : ⌊x/d⌋₊ ≠ m-1-i.val),zero_mul]

theorem step_det (m : ℕ) (a : ℕ → ℕ → ℝ) (hd : 0 < d) :
    measureFredholmDet (volume.restrict (Ioi (0:ℝ))) (stepKernel m a d) =
      (1 - Matrix.of fun i j : Fin m => a i.val j.val).det := by
  have he : stepKernel m a d =
      fun x y => ∑ i : Fin m, stepF d i x * stepG a d i y := funext fun x => funext (step_sum m a d x)
  rw [he,measureFredholmDet_finRank _ _ (fg_integrable hd a)]
  simp_rw [fg_integral hd]

end
end KPZ.Schur
