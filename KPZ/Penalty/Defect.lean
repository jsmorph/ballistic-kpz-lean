module

public import KPZ.Penalty.Correction

@[expose] public section

namespace KPZ.Penalty

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Vertex

def duration (Λ : ℕ) (a b : Vertex) :=
  ((b.height:ℝ) - a.height) * (tau Λ:ℝ) / 2

def charge (Λ : ℕ) (a b : Vertex) (r : ℝ) := v Λ * duration Λ a b - r

def defect (Λ : ℕ) (a b : Vertex) (r : ℝ) (z : Environment) :=
  charge Λ a b r - correction Λ b z + correction Λ a z

variable {Λ : ℕ} {z : Environment} {a b c : Vertex} {r s : ℝ} {p : List Vertex}

theorem duration_site (Λ : ℕ) (j k x y : ℤ) :
    duration Λ (.site j x) (.site k y) = ((k:ℝ)-j) * (tau Λ:ℝ) := by
  simp only [duration,Vertex.height,Int.cast_mul,Int.cast_ofNat]
  ring

theorem charge_append (Λ : ℕ) (a b c : Vertex) (r s : ℝ) :
    charge Λ a c (r+s) = charge Λ a b r + charge Λ b c s := by
  unfold charge duration
  ring

theorem defect_append (Λ : ℕ) (a b c : Vertex) (r s : ℝ) (z : Environment) :
    defect Λ a c (r+s) z = defect Λ a b r z + defect Λ b c s z := by
  unfold defect
  rw [charge_append Λ a b c]
  ring

theorem arrival_leaving
    (hz : ∀ a d, potential Λ (advance a d) z - potential Λ a z ≤ cost Λ a d z)
    {j x k y : ℤ} (hx : x = k ∨ x = k+1) (hy : y = k ∨ y = k+1) :
    potential Λ (j+1,y) z - v Λ * (tau Λ:ℝ) / 2 ≤ arrival Λ (j,x) z := by
  obtain ⟨d,hd,hp⟩ := (Step.cross (Λ := Λ) (z := z) (j := j) x k y hx hy).dominated
  have h := hz (j,x) d
  simp only [cost,advance,hd] at h
  simp only [arrival,cost]
  linarith

theorem Arc.defect_nonneg (e : Arc Λ z a b r)
    (hz : ∀ a d, potential Λ (advance a d) z - potential Λ a z ≤ cost Λ a d z) :
    0 ≤ defect Λ a b r z := by
  cases e with
  | stay j x =>
    have h := hz (j,x) .stay
    simp only [advance,Move.dest,cost] at h
    simp only [defect,charge,correction,duration_site,Int.cast_add,Int.cast_one]
    linarith
  | enter j x k hx =>
    have h : correction Λ (.mid j k) z ≤ arrival Λ (j,x) z := by
      rcases hx with rfl|rfl
      · exact min_le_left _ _
      · exact min_le_right _ _
    simp only [arrival,cost] at h
    rw [defect,charge,show correction Λ (.site j x) z = potential Λ (j,x) z by rfl]
    simp only [duration,Vertex.height,Int.cast_add,Int.cast_one]
    linarith
  | leave j k y hy =>
    have h : potential Λ (j+1,y) z - v Λ * (tau Λ:ℝ) / 2 ≤ correction Λ (.mid j k) z :=
      le_min (arrival_leaving hz (.inl rfl) hy) (arrival_leaving hz (.inr rfl) hy)
    rw [defect,charge,show correction Λ (.site (j+1) y) z = potential Λ (j+1,y) z by rfl]
    simp only [duration,Vertex.height,Int.cast_add,Int.cast_one,Int.cast_mul,Int.cast_ofNat]
    linarith

theorem Walk.defect_nonneg (w : Walk Λ z a b r p)
    (hz : ∀ a d, potential Λ (advance a d) z - potential Λ a z ≤ cost Λ a d z) :
    0 ≤ defect Λ a b r z := by
  induction w with
  | nil => simp [defect,charge,duration]
  | @cons a b c r s p e _ ih =>
    rw [defect_append Λ a b c]
    exact add_nonneg (e.defect_nonneg hz) ih

/-- On one event of probability one the correction works for every finite directed path. -/
theorem defect_nonnegative (hΛ : 0 < Λ) :
    ∀ᵐ z ∂world Λ, ∀ a b r p, Walk Λ z a b r p → 0 ≤ defect Λ a b r z := by
  filter_upwards [potential_steps hΛ] with z hz a b r p w using w.defect_nonneg hz

theorem integral_defect (hΛ : 0 < Λ) (j k x y : ℤ) {R : Environment → ℝ}
    (hR : Integrable R (world Λ)) :
    (∫ z, defect Λ (.site j x) (.site k y) (R z) z ∂world Λ) =
      charge Λ (.site j x) (.site k y) (∫ z, R z ∂world Λ) := by
  have hi := (integrable_const (v Λ * duration Λ (.site j x) (.site k y))).sub hR
  have hj : Integrable (fun z => v Λ * duration Λ (.site j x) (.site k y) - R z -
      correction Λ (.site k y) z) (world Λ) := hi.sub (integrable_correction Λ _)
  change Integrable (fun z => v Λ * duration Λ (.site j x) (.site k y) - R z) (world Λ) at hi
  unfold defect charge
  rw [integral_add hj (integrable_correction Λ _),
    integral_sub hi (integrable_correction Λ _),integral_sub (integrable_const _) hR,
    integral_correction hΛ,integral_correction hΛ]
  simp

end
end KPZ.Penalty
