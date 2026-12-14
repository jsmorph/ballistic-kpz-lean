module

public import KPZ.Junction.MaxTail

@[expose] public section

namespace KPZ.Junction

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Comparison ProbabilityTheory

variable {A B R J P T : ℕ} {x y : Point}

theorem distinct_multiple {x y o : ℤ} (h : R < A)
    (he : |(o+A*x)-(o+A*y)| ≤ (R:ℤ)) : x = y := by
  rw [add_sub_add_left_eq_sub,← mul_sub,abs_mul,Int.abs_natCast] at he
  by_contra hne
  have ht : 1 ≤ |x-y| := by rw [abs_eq_max_neg]; omega
  have hx := mul_le_mul_of_nonneg_left ht (Int.natCast_nonneg A)
  omega

theorem diagonal_far (ha : R < A) (hb : R < B) (o : Point) (hne : x ≠ y) :
    R < Lattice.distance (diagonal A B o x) (diagonal A B o y) := by
  by_contra! h
  simp only [distance_bounds,diagonal] at h
  have ht := distinct_multiple ha h.1
  have hx := distinct_multiple hb h.2
  exact hne (Prod.ext (by omega) (by omega))

def spatialSpacing (P T : ℕ) := 2*savingRadius P T+1

def timeSpacing (J P T : ℕ) := J+2*T+2*spatialSpacing P T

def savingBound (J P T : ℕ) : ℝ := (4*(chainBound P * (4*timeSpacing J P T+1)))^2

theorem savingBound_pos (J P T : ℕ) : 0 < savingBound J P T := by
  have := chainBound_pos P
  unfold savingBound
  positivity

namespace Setup

variable (c : Setup)

theorem saving_diagonal_indep (ha : 2*savingRadius P T < A) (hb : 2*savingRadius P T < B)
    (o : Point) :
    iIndepFun (fun x => c.saving P T (diagonal A B o x)) (inputs c.Λ) :=
  Uses.iIndep (fun x => c.saving_uses P T (diagonal A B o x))
    (fun x => c.saving_measurable P T (diagonal A B o x))
    (fun _ _ h => c.base_disjoint (diagonal_far ha hb o h)) c.Λ

theorem saving_map (P T : ℕ) (z y : Point) :
    (inputs c.Λ).map (c.saving P T z) = (inputs c.Λ).map (c.saving P T y) := by
  have he : c.saving P T z = c.saving P T y ∘ shift (c.base (z-y)) := by
    funext ω
    rw [Function.comp_apply,← c.saving_translate,add_sub_cancel]
  have hs := shift_law c.Λ (c.base (z-y))
  rw [he,← Measure.map_map (c.saving_measurable _ _ _) hs.measurable,hs.map_eq]

theorem saving_same (P T : ℕ) (z y : Point) (u : ℝ) :
    (inputs c.Λ).real {ω | u ≤ c.saving P T z ω} =
    (inputs c.Λ).real {ω | u ≤ c.saving P T y ω} := by
  have he := congrArg (fun ν : Measure ℝ => ν (Set.Ici u)) (c.saving_map P T z y)
  simp only [Measure.map_apply (c.saving_measurable _ _ _) measurableSet_Ici] at he
  exact congrArg ENNReal.toReal he

theorem saving_tail (hs : Spacing J P) (ht : 0 < T) (z : Point)
    {u : ℝ} (hu : 0 < u) :
    (inputs c.Λ).real {ω | u ≤ c.saving P T z ω} ≤ savingBound J P T/u^2 := by
  let A := timeSpacing J P T
  let B := spatialSpacing P T
  have hB : 2*savingRadius P T < B := Nat.lt_succ_self _
  have hA : 2*savingRadius P T < A := by unfold A timeSpacing spatialSpacing; omega
  have hk : 0 < chainBound P * (4*A+1) := mul_pos (chainBound_pos _) (by positivity)
  exact square_tail (c.saving_diagonal_indep hA hB z)
    (fun _ => c.saving_measurable _ _ _) (fun _ => c.saving_integrable _ _ _)
    (fun _ => c.saving_same _ _ _ z u) hk (c.upRight_saving hs ht le_rfl z) hu

end Setup

end
end KPZ.Junction
