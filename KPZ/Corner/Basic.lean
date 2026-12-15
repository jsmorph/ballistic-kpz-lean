module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

namespace KPZ.Corner

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

abbrev Cell := ℤ × ℕ
abbrev Shape := Finset Cell

def Fits (u : ℕ → ℤ) (N : ℕ) (D : Shape) : Prop :=
  (∀ x ∈ D, x.2 < N ∧ u x.2 ≤ x.1) ∧
  ∀ x ∈ D, ∀ y : Cell, y ≤ x → u y.2 ≤ y.1 → y ∈ D

def corners (D : Shape) : Shape :=
  D.filter fun x => ∀ y ∈ D, x ≤ y → y = x

def rate (p : Shape → ℝ → ℝ) (D : Shape) (t : ℝ) :=
  ∑ x ∈ corners D, (p (D.erase x) t - p D t)

def Solves (u : ℕ → ℤ) (N : ℕ) (p : Shape → ℝ → ℝ) :=
  ∀ D, Fits u N D →
    p D 0 = (if D = ∅ then 1 else 0) ∧
    ContinuousOn (p D) (Set.Ici 0) ∧
    ∀ t : ℝ, 0 < t → HasDerivAt (p D) (rate p D t) t

variable {u : ℕ → ℤ} {N : ℕ} {D : Shape} {x : Cell}

@[simp] theorem mem_corners :
    x ∈ corners D ↔ x ∈ D ∧ ∀ y ∈ D, x ≤ y → y = x :=
  Finset.mem_filter

theorem Fits.erase (hD : Fits u N D) (hx : x ∈ corners D) :
    Fits u N (D.erase x) := by
  refine ⟨fun y hy => hD.1 y (Finset.mem_of_mem_erase hy),?_⟩
  intro z hz y hy hu
  obtain ⟨hne,hz'⟩ := Finset.mem_erase.mp hz
  refine Finset.mem_erase.mpr ⟨?_,hD.2 z hz' y hy hu⟩
  rintro rfl
  exact hne ((mem_corners.mp hx).2 z hz' hy)

end
end KPZ.Corner
