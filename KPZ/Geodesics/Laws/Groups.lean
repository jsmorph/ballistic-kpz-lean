module

public import KPZ.Geodesics.Laws.Mapping
public import Mathlib.Probability.ProductMeasure

@[expose] public section

namespace KPZ.Geodesics

open MeasureTheory Filter Set Topology
open KPZDirectedLandscape
open scoped NNReal ENNReal
noncomputable section

namespace Laws

open Intrinsic Intervals Interpolation Fields Calibration
open KPZDirectedLandscape.FieldProbability

variable {W A : ℕ → ℝ} {k : ℕ → ℕ} {ν : FieldLaw} {F : Passage}
  {D B C p G M R L r x y z s t u a b c d : ℝ} {N T : ℝ≥0}
  {i j o : ℤ} {n m : ℕ} {ρ : Timeline} {w α : ℝ}
  {q : R4up} {v : Vertex} {l : ℤ}

open ProbabilityTheory

variable {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
  {S : ι → Finset ℝ}

def Before (S T : Finset ℝ) := ∀ a ∈ S, ∀ b ∈ T, a ≤ b

def SeparatedTimes (S : ι → Finset ℝ) :=
  Pairwise fun i j => Before (S i) (S j) ∨ Before (S j) (S i)

abbrev CellIndex (S : ι → Finset ℝ) := (i : ι) × ↥(cells (S i))

omit [Fintype ι] in
theorem cells_disjoint (hs : SeparatedTimes S) :
    Separated (fun p : CellIndex S => p.2.val) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ hn
  by_cases hij : i = j
  · subst j
    exact cells_separated (S i) (show x ≠ y from fun he => hn (by rw [he]))
  have hx := (mem_cells.mp x.property).1
  have hy := (mem_cells.mp y.property).1
  exact (hs hij).imp (fun he => he _ hx.2 _ hy.1) (fun he => he _ hy.2 _ hx.1)

theorem cells_independent (hs : SeparatedTimes S) :
    iIndepFun (β := fun i => cells (S i) → Slice)
      (fun i (ρ : Timeline) => (cells (S i)).restrict ρ) process := by
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (cells_law (S i)).measurable.aemeasurable)).mpr
  let μ (i : ι) (q : cells (S i)) := clocks (duration q.val.1 q.val.2)
  have hp := independent_law (q := fun p : CellIndex S => p.2.val)
    (fun p => cells_pos _ p.2) (cells_disjoint hs)
  have hm := Measure.infinitePi_map_piCurry μ
  simp only [Measure.infinitePi_eq_pi] at hm
  have he := Measure.map_map (μ := process)
    (MeasurableEquiv.piCurry (fun i (_ : cells (S i)) => Slice)).measurable hp.measurable
  rw [hp.map_eq] at he
  have ht (i : ι) :
      process.map (fun ρ => (cells (S i)).restrict ρ) = Measure.pi (μ i) :=
    (cells_law (S i)).map_eq
  simp_rw [ht]
  exact he.symm.trans hm

theorem uses_independent (hs : SeparatedTimes S) {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {f : (i : ι) → Timeline → X i}
    (h : ∀ i, ∃ g : (cells (S i) → Slice) → X i, Measurable g ∧
      ∀ ρ, Intervals.Coherent (S i) ρ → g ((cells (S i)).restrict ρ) = f i ρ) :
    iIndepFun f process := by
  choose g hm he using h
  apply ((cells_independent hs).comp g hm).congr
  intro i
  filter_upwards [coherent_ae (X := id) inactive concat (S i)] with ρ hρ
  exact he i ρ hρ

end Laws

end
end KPZ.Geodesics
