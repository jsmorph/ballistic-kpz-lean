module

public import KPZ.GOE.Normalization
public import PaperLib.Probability.RandomMatrixUniversality.GOETridiagonal

@[expose] public section

namespace KPZ.GOE

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal
noncomputable section

open Matrix TauCeti.Probability

variable {m : ℕ}

theorem largest_fromArray (g : ArraySample m) :
    largest (fromArray g) = Real.sqrt (m+1:ℕ) *
      (isHermitian_gaussianEnsemble 1 (m+1) g).eigenvalues₀ (first m) := by
  have h := isHermitian_gaussianEnsemble 1 (m+1) g
  have hp : 0 < Real.sqrt (m+1:ℕ) := by positivity
  have he {A B : Matrix (Index m) (Index m) ℂ} (ha : A.IsHermitian) (hb : B.IsHermitian)
      (e : A = B) : ha.eigenvalues₀ = hb.eigenvalues₀ := by subst B; rfl
  rw [largest_eq,← eigenvalues₀_map_ofReal (symmetric (fromArray g)),
    he _ (h.smul (Complex.conj_ofReal _)) (matrix_fromArray g),h.eigenvalues₀_smul_of_pos hp]

theorem edge_fromArray (g : ArraySample m) :
    edge m (fromArray g) = ((m:ℝ)+1)^(2/3:ℝ) *
      ((isHermitian_gaussianEnsemble 1 (m+1) g).eigenvalues₀ (first m) - 2) := by
  rw [edge,largest_fromArray,Nat.cast_add,Nat.cast_one]
  exact edge_scale _ _ (by positivity)

theorem edge_probability (m : ℕ) (s : ℝ) :
    (law m).real {x | edge m x ≤ s} =
    (gaussianMatrixMeasure (m+1)).real {g | ((m:ℝ)+1)^(2/3:ℝ) *
      ((isHermitian_gaussianEnsemble 1 (m+1) g).eigenvalues₀ (first m) - 2) ≤ s} := by
  rw [Measure.real,← (fromArray_law m).map_eq,
    Measure.map_apply (fromArray_law m).measurable (measurableSet_le (measurable_edge m)
      measurable_const)]
  simp only [Set.preimage_ofPred_eq,edge_fromArray,gaussianMatrixMeasure_def,Measure.real]

end
end KPZ.GOE
