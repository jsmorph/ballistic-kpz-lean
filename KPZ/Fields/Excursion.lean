module

public import KPZ.Fields.Cell
public import KPZ.Intervals.Covariance

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Equilibrium Intervals

variable {π : ProbabilityMeasure Profile} {A : Box} {s r : ℝ} {y : Profile} {j : ℤ}

def peak (A : Box) (s : ℝ) : Profile → ℝ :=
  (insert 0 A).sup' (Finset.insert_nonempty _ _) (fun i y => s * (pin y i : ℝ))

theorem peak_le (h : ∀ i ∈ insert (0 : ℤ) A, s * (pin y i : ℝ) ≤ r) :
    peak A s y ≤ r := by
  rw [peak,Finset.sup'_apply]
  exact Finset.sup'_le _ _ h

theorem le_peak (hj : j ∈ A) (s : ℝ) (y : Profile) : s * (pin y j : ℝ) ≤ peak A s y := by
  rw [peak,Finset.sup'_apply]
  exact Finset.le_sup' (fun i => s * (pin y i : ℝ)) (Finset.mem_insert_of_mem hj)

theorem peak_nonneg (A : Box) (s : ℝ) (y : Profile) : 0 ≤ peak A s y := by
  rw [peak,Finset.sup'_apply]
  simp

@[fun_prop] theorem peak_continuous (A : Box) (s : ℝ) : Continuous (peak A s) :=
  Continuous.finset_sup' _ fun i _ =>
    continuous_const.mul ((continuous_coordinate i).comp continuous_pin)

theorem peak_integrable (hπ : StationarySlopes π) (A : Box) (s : ℝ) :
    Integrable (peak A s) (π : Measure Profile) := by
  apply Finset.sup'_mem {f : Profile → ℝ | Integrable f (π : Measure Profile)}
    (fun _ h _ g => Integrable.sup h g)
  exact fun i _ => (centered_pin hπ.integrable hπ.centered i).1.const_mul s

def excursion (A : Box) : Profile → ℝ := peak A 1 ⊔ peak A (-1)

theorem excursion_le (h0 : 0 ≤ r) (h : ∀ i ∈ A, |(pin y i : ℝ)| ≤ r) : excursion A y ≤ r := by
  change max (peak A 1 y) (peak A (-1) y) ≤ r
  apply max_le <;> apply peak_le <;> intro i hi
  · rcases Finset.mem_insert.mp hi with rfl|hi
    · simpa using h0
    · rw [one_mul]; exact (le_abs_self _).trans (h i hi)
  · rcases Finset.mem_insert.mp hi with rfl|hi
    · simpa using h0
    · rw [neg_one_mul]; exact (neg_le_abs _).trans (h i hi)

theorem excursion_nonneg (A : Box) (y : Profile) : 0 ≤ excursion A y :=
  (peak_nonneg A 1 y).trans (le_max_left _ _)

theorem pin_le_excursion (hj : j ∈ A) (y : Profile) :
    |(pin y j : ℝ)| ≤ excursion A y := by
  rw [abs_eq_max_neg]
  apply max_le_max
  · simpa using le_peak hj 1 y
  · simpa using le_peak hj (-1) y

@[fun_prop] theorem excursion_continuous (A : Box) : Continuous (excursion A) :=
  (peak_continuous _ _).sup (peak_continuous _ _)

theorem excursion_integrable (hπ : StationarySlopes π) (A : Box) :
    Integrable (excursion A) (π : Measure Profile) :=
  (peak_integrable hπ _ _).sup (peak_integrable hπ _ _)

theorem pin_shift (a : ℤ) (y : Profile) (i : ℤ) :
    pin (shift a y) i = pin y (i+a) - pin y a := by
  simpa [translation] using (translation a).pin_eq y i

theorem pin_reflect (y : Profile) (i : ℤ) : pin (reflect 0 y) i = pin y (-i) := by
  simpa [reflection] using (reflection 0).pin_eq y i

end
end KPZ.Fields
