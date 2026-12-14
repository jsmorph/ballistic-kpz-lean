module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

@[expose] public section

namespace KPZ

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped NNReal
noncomputable section

namespace GOE

abbrev Index (m : ℕ) := Fin (m+1)
abbrev Upper (m : ℕ) := {p : Index m × Index m // p.1 ≤ p.2}
abbrev Sample (m : ℕ) := Upper m → ℝ

def law (m : ℕ) : Measure (Sample m) :=
  Measure.pi (fun p : Upper m => gaussianReal 0 (if p.val.1 = p.val.2 then 2 else 1))

instance (m : ℕ) : IsProbabilityMeasure (law m) := by
  unfold law
  infer_instance

variable {m : ℕ}

def entry (i j : Index m) : Upper m :=
  ⟨(min i j,max i j), (min_le_left i j).trans (le_max_left i j)⟩

def matrix (x : Sample m) : Matrix (Index m) (Index m) ℝ :=
  Matrix.of (fun i j => x (entry i j))

theorem symmetric (x : Sample m) : (matrix x).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, star_trivial, matrix, Matrix.of_apply]
  congr 1
  exact Subtype.ext (Prod.ext (min_comm j i) (max_comm j i))

theorem matrix_continuous : Continuous (matrix (m := m)) :=
  continuous_matrix fun i j => continuous_apply (entry i j)

def largest (x : Sample m) := sSup (spectrum ℝ (matrix x))

theorem largest_isGreatest (x : Sample m) : IsGreatest (spectrum ℝ (matrix x)) (largest x) := by
  unfold largest
  rw [(symmetric x).spectrum_real_eq_range_eigenvalues]
  exact Finite.isGreatest_ciSup _

theorem largest_le (x : Sample m) (c : ℝ) :
    largest x ≤ c ↔ (algebraMap ℝ (Matrix (Index m) (Index m) ℝ) c - matrix x).PosSemidef := by
  let a := algebraMap ℝ (Matrix (Index m) (Index m) ℝ)
  have hh : (a c).IsHermitian := by
    unfold a
    rw [Matrix.algebraMap_eq_diagonal]
    exact Matrix.isHermitian_diagonal _
  have hs (u : ℝ) : u ∈ spectrum ℝ (a c - matrix x) ↔ c-u ∈ spectrum ℝ (matrix x) := by
    rw [spectrum.mem_iff,spectrum.mem_iff,map_sub]
    change ¬ IsUnit (a u - (a c - matrix x)) ↔ ¬ IsUnit (a c - a u - matrix x)
    rw [show a u - (a c - matrix x) = -(a c - a u - matrix x) by abel, IsUnit.neg_iff]
  rw [posSemidef_iff_isHermitian_and_spectrum_nonneg,
    and_iff_right (hh.sub (symmetric x))]
  constructor
  · intro hl u hu
    have := ((largest_isGreatest x).2 ((hs u).mp hu)).trans hl
    exact sub_nonpos.mp (by simpa using sub_nonpos.mpr this : 0 - u ≤ 0)
  · intro h
    have hu := (hs (c - largest x)).mpr (by rw [sub_sub_cancel]; exact (largest_isGreatest x).1)
    exact sub_nonneg.mp (h hu)

@[fun_prop] theorem measurable_largest : Measurable (largest (m := m)) := by
  apply measurable_of_Iic
  intro c
  simp only [Set.preimage,Set.mem_Iic,largest_le]
  exact (isClosed_setOfPred_posSemidef.preimage
    (continuous_const.sub matrix_continuous)).measurableSet

def edge (m : ℕ) (x : Sample m) : ℝ :=
  ((m : ℝ)+1) ^ (1/6 : ℝ) * (largest x - 2 * Real.sqrt (m+1))

@[fun_prop] theorem measurable_edge (m : ℕ) : Measurable (edge m) := by
  unfold edge
  fun_prop

end GOE

def IsTracyWidomGOE (ν : ProbabilityMeasure ℝ) : Prop :=
  TendstoInDistribution GOE.edge atTop id GOE.law (ν : Measure ℝ)

theorem goe_unique {ν ν' : ProbabilityMeasure ℝ}
    (h : IsTracyWidomGOE ν) (h' : IsTracyWidomGOE ν') : ν = ν' := by
  have eq := tendsto_nhds_unique h.tendsto h'.tendsto
  apply Subtype.ext
  simpa using congrArg ProbabilityMeasure.toMeasure eq

end
end KPZ
