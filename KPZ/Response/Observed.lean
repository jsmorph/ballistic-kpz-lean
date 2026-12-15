module

public import KPZ.Response.FirstRing
public import KPZ.Response.Retained

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Marks Harris
open scoped ENNReal

namespace Exposure

/-- A bounded test of the history supported on a specified trajectory.
Deleting rings missed by that trajectory cannot decrease the test. -/
structure Observed (x : ℤ) (w : List Move) (D : History → ℝ≥0∞) : Prop where
  bounded : ∀ r, D r ≤ 1
  path : ∀ r, D r ≠ 0 → Path r x w
  decreases : ∀ ⦃r s⦄, Retained x w r s → D s ≤ D r

variable {x : ℤ} {w : List Move} {a : Move} {D F : History → ℝ≥0∞} {p q r s : History}

theorem Observed.no_move (h : Observed x [] D) : Decreasing D := by
  intro r s hrs
  by_cases hd : D s = 0
  · simp [hd]
  exact h.decreases (Retained.empty hrs (unvisited (h.path s hd)))

theorem Observed.zero (h : Observed x (a::w) D) (r : History) (hx : x ∉ r) : D r = 0 :=
  by_contra fun hd => hx (first_occurs (h.path r hd))

theorem Observed.next (h : Observed x (a::w) D) (hx : x ∉ p) :
    Observed (a.dest x) w (fun r => D (p ++ x::r)) where
  bounded _ := h.bounded _
  path _ hr := skip_front (h.path _ hr) hx
  decreases _ _ hr := h.decreases ((Retained.act a hr).front (List.Sublist.refl p) hx)

theorem Observed.prefix (h : Observed x (a::w) D) (q : History) :
    Decreasing (fun p => firstWeight x D (p,q)) := by
  intro r s hrs
  by_cases hx : x ∈ s
  · simp [firstWeight,hx]
  have hx' : x ∉ r := fun hm => hx (hrs.subset hm)
  simp only [firstWeight,hx,hx',ite_false]
  by_cases hd : D (s ++ x::q) = 0
  · simp [hd]
  have hq := skip_front (h.path _ hd) hx
  exact h.decreases ((Retained.act a (Retained.refl hq)).front hrs hx)

theorem Observed.first_bound (h : Observed x (a::w) D) (p q : History) :
    firstWeight x D (p,q) ≤ 1 := by
  simp only [firstWeight]
  split
  · exact zero_le_one
  · exact h.bounded _

def remainder (x : ℤ) (w : List Move) (D F : History → ℝ≥0∞) (r : History) :=
  F (unobserved x w r) * D r

theorem first_remainder (x : ℤ) (a : Move) (w : List Move) (D F : History → ℝ≥0∞)
    (p q : History) :
    firstWeight x (remainder x (a::w) D F) (p,q) =
      F (p ++ unobserved (a.dest x) w q) * firstWeight x D (p,q) := by
  by_cases h : x ∈ p
  · simp [firstWeight,h]
  · simp [firstWeight,h,remainder,unobserved_front h]

end Exposure

end Response

end
end KPZ
