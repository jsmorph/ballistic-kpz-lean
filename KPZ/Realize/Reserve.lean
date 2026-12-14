module

public import KPZ.Realize.Cycles

@[expose] public section

namespace KPZ.Realize

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Tests Hull

variable {c : Setup} {z y x : Point} {P L J D : ℕ} {w : List Point}
  {ω : Inputs} {u p : ℝ}

def funds (c : Setup) (P : ℕ) (z : Point) (L : ℕ) (ω : Inputs) :=
  2*joinBound P * Lattice.bestList z L 1 (fun x => c.light P x ω)

theorem shift_cost (x z : Point) (w : List Point) :
    Lattice.cost z w ≤ Lattice.distance z x + Lattice.cost x w := by
  cases w with
  | nil => simp [Lattice.cost]
  | cons y w =>
    have h := distance_add (z := z) (x := x) (y := y) le_rfl le_rfl
    rw [Lattice.cost,Lattice.cost,← add_assoc]
    exact Nat.add_le_add_right h _

theorem charge_le (h : Plan J x y w) (hz : Lattice.distance z x + (y.1-x.1).toNat ≤ L) :
    c.chargeList P w ω ≤ funds c P z L ω := by
  have hv : Lattice.Valid z L 1 w := ⟨(shift_cost _ _ _).trans
    ((Nat.add_le_add_left h.valid.1 _).trans hz),h.valid.2⟩
  exact mul_le_mul_of_nonneg_left (hv.le_bestList (fun x => c.light_nonneg P x ω))
    (mul_nonneg (by norm_num) (joinBound_pos _).le)

theorem funds_nonneg (c : Setup) (P : ℕ) (z : Point) (L : ℕ) (ω : Inputs) :
    0 ≤ funds c P z L ω := mul_nonneg (mul_nonneg (by norm_num) (joinBound_pos _).le)
      (Lattice.bestList_nonneg (fun x => c.light_nonneg P x ω) _ _ _)

theorem funds_mean (c : Setup) (P : ℕ) (z : Point) (L : ℕ) :
    Integrable (funds c P z L) (inputs c.Λ) ∧
      (∫ ω, funds c P z L ω ∂inputs c.Λ) ≤ chainBound P * (L+1) := by
  obtain ⟨hi,hb⟩ := c.light_list P z L
  refine ⟨hi.const_mul _,?_⟩
  unfold funds chainBound
  rw [integral_const_mul,mul_assoc (2*joinBound P)]
  exact mul_le_mul_of_nonneg_left hb (mul_nonneg (by norm_num) (joinBound_pos _).le)

theorem funds_tail (c : Setup) (z : Point) (hu : 0 < u) (hb : chainBound P*(L+1) ≤ p*u) :
    (inputs c.Λ).real {ω | u ≤ funds c P z L ω} ≤ p := by
  obtain ⟨hi,hm⟩ := funds_mean c P z L
  apply (mul_le_mul_iff_right₀ hu).mp
  rw [mul_comm u p]
  exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (funds_nonneg c P z L)) hi _).trans
    (hm.trans hb)

theorem final_leg (c : Setup) (hs : Spacing J P)
    (ht : (J:ℤ) ≤ y.1-x.1) (hl : (y.1-x.1).toNat ≤ D)
    (hx : 2*|y.2-x.2| ≤ y.1-x.1) (ω : Inputs) :
    Travel c P ω x y (funds c P y (2*D) ω) (c.around x (D+3*P)) := by
  obtain ⟨w,hw⟩ := plan_slow hs ht hx
  apply (Travel.of_linked (c.connect_near hs hw ω)).mono
  · apply charge_le hw
    rw [distance_symm]
    have := hw.cone.distance
    omega
  intro a ha
  exact (show Lattice.distance x (c.tile a) ≤ _ from ha).trans (Nat.add_le_add_right hl _)

end
end KPZ.Realize
