module

public import KPZ.ReferenceShape.Rectangle
public import KPZ.Comparison.Shape.Aggregate

@[expose] public section

namespace KPZ.ReferenceShape

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability
open Reference Set Comparison.Endpoint
open Response (walk)

variable {m : ℕ} {i j k : ℤ} {x y z r s d t u v : ℝ} {a b c : Rate}
open ReferenceSpatial ReferenceCompact

variable {l : ℤ} {D R : ℝ} {w : State}
open Profiles KPZDirectedLandscape Intrinsic Drift Geodesics

variable {τ : Time} {Q : FieldLaw} {γ : ProbabilityMeasure Realization} {n : ℕ}
open Calibration (cellParameter cellParameter_ge)

variable {ε C : ℝ} {F : Passage}

def grid (τ : Time) (z : ℝ) (i : ℤ) := z + i*canonicalWidth τ

def width (i j : ℤ) := |(j:ℝ)-i| + 2

def OnGrid (τ : Time) (z r : ℝ) (F : Passage) :=
  ∀ i j : ℤ, Rect τ (grid τ z i) (grid τ z j) (cellParameter (cellParameter r i) j)
    (width i j) F

def mass := 108*Comparison.Shape.factor*Comparison.Shape.factor

theorem grid_bound (ha : Approximation Q) (hQ : Laws.Invariants Q)
    (hm : ∀ᵐ F ∂(Q : Measure Passage), Monge F)
    (τ : Time) (z : ℝ) (hr : 1 ≤ r) :
    Except (Q : Measure Passage) (mass*exp (-r)) (OnGrid τ z r) := by
  have hf := zero_lt_one.trans_le Comparison.Shape.factor_one
  have hw := canonicalWidth_pos τ
  refine Comparison.Shape.aggregate (by positivity : 0 ≤ 108*Comparison.Shape.factor)
    (fun i s F => ∀ j, Rect τ (grid τ z i) (grid τ z j) (cellParameter s j) (width i j) F)
    hr ?_
  intro i s hs
  refine Comparison.Shape.aggregate (by norm_num : (0:ℝ) ≤ 108)
    (fun j t => Rect τ (grid τ z i) (grid τ z j) t (width i j)) hs ?_
  intro j t ht
  refine rectangle ha hQ hm τ ht (by unfold width; linarith [abs_nonneg ((j:ℝ)-i)]) ?_
  unfold grid width
  rw [add_sub_add_left_eq_sub,← sub_mul,abs_mul,abs_of_pos hw]
  linarith only [hw]

theorem grid_decompose (τ : Time) (x z : ℝ) :
    ∃ i : ℤ, x ∈ Icc (grid τ z i) (grid τ z i+canonicalWidth τ) ∧
      |(x-z)/canonicalWidth τ - i| ≤ 1 := by
  have hw := canonicalWidth_pos τ
  let a := (x-z)/canonicalWidth τ
  have hl := Int.floor_le a
  have hu := Int.lt_floor_add_one a
  refine ⟨⌊a⌋,?_,abs_le.mpr ⟨by change -1 ≤ a-⌊a⌋; linarith,
    by change a-⌊a⌋ ≤ 1; linarith⟩⟩
  unfold a at hl hu
  rw [le_div_iff₀ hw] at hl
  rw [div_lt_iff₀ hw] at hu
  unfold grid
  exact ⟨by linarith,by linarith⟩

theorem grid_cost (τ : Time) (z : ℝ) (i j : ℤ) :
    (grid τ z j - grid τ z i)^2/τ.val = ((j:ℝ)-i)^2*canonicalHeight τ := by
  have hh := canonicalHeight_pos τ
  unfold grid
  rw [add_sub_add_left_eq_sub,← sub_mul,canonicalWidth_sq,← canonicalHeight_cube τ]
  field_simp

theorem normalized_cost (τ : Time) (x y z : ℝ) :
    τ.val*squareCost ((y-x)/τ.val) =
      ((y-z)/canonicalWidth τ-(x-z)/canonicalWidth τ)^2 * canonicalHeight τ := by
  have hh := canonicalHeight_pos τ
  rw [squareCost_apply,← sub_div,sub_sub_sub_cancel_right,canonicalWidth_sq,
    ← canonicalHeight_cube τ]
  field_simp

end
end KPZ.ReferenceShape
