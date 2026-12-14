module

public import KPZ.Activation.Events
public import KPZ.Junction.Budget
public import KPZ.Junction.Allowance

@[expose] public section

namespace KPZ.Access

open MeasureTheory Set Penalty Road Local Junction Filter
open scoped Classical
noncomputable section

variable {c : Setup} {J P B L N : ℕ} {ω : Inputs} {z x y : Point} {H p : ℝ}

def budget (c : Setup) (P B : ℕ) (z : Point) (ω : Inputs) :=
  Lattice.bestList z (20*B) 1 (fun x => c.light P x ω)

theorem budget_measurable (c : Setup) (P B : ℕ) (z : Point) : Measurable (budget c P B z) :=
  Lattice.measurable_bestList (c.light_measurable P) _ _ _

theorem budget_nonneg (c : Setup) (P B : ℕ) (z : Point) (ω : Inputs) :
    0 ≤ budget c P B z ω :=
  Lattice.bestList_nonneg (fun x => c.light_nonneg P x ω) _ _ _

theorem budget_uses (c : Setup) (P B : ℕ) (z : Point) :
    Uses (box c.f (c.base z) (40*B+Junction.radius P)) (budget c P B z) := by
  intro ω η he
  unfold budget Lattice.bestList
  refine iSup_congr fun w => congrArg List.sum (List.map_congr_left fun u hu => ?_)
  have h := w.property.tour.subset_ball (List.mem_toFinset.mpr hu)
  have hx : Lattice.distance z u ≤ 40*B := by
    have := mem_ball.mp h
    omega
  exact c.light_uses P u ω η fun p hp => he p (box_add (c.base_near.mpr hx) hp)

theorem single_le (h : Lattice.distance z x ≤ 20*B) (c : Setup) (P : ℕ) (ω : Inputs) :
    c.light P x ω ≤ budget c P B z ω := by
  have hu : Lattice.Valid z (20*B) 1 [x] :=
    ⟨by simpa [Lattice.cost],List.nodup_iff_count_le_one.mp (by simp)⟩
  simpa [budget] using hu.le_bestList (fun y => c.light_nonneg P y ω)

theorem total_le {D : ℕ} (hd : D ≤ B) (hz : Lattice.distance z x ≤ 2*B)
    (c : Setup) (P : ℕ) (ω : Inputs) :
    c.localBudget P D x ω ≤ 2*joinBound P * (((2*D+1:ℕ):ℝ)^2 * budget c P B z ω) := by
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (joinBound_pos _).le)
  unfold Setup.neighborhood
  apply le_trans (b := ∑ _u ∈ Lattice.ball x D, budget c P B z ω)
  · refine Finset.sum_le_sum fun y hy => single_le ?_ _ _ _
    exact (distance_add hz (mem_ball.mp hy)).trans (by omega)
  rw [Finset.sum_const,nsmul_eq_mul,ball_size,Nat.cast_pow]

theorem shifted_cost (z x : Point) (w : List Point) :
    Lattice.cost z w ≤ Lattice.distance z x + Lattice.cost x w := by
  cases w with
  | nil => simp [Lattice.cost]
  | cons y w =>
    have hx := distance_add (le_refl (Lattice.distance z x)) (le_refl (Lattice.distance x y))
    simp only [Lattice.cost]
    omega

theorem plan_le {w : List Point} (h : Plan J x y w)
    (hz : Lattice.distance z x + (y.1-x.1).toNat ≤ 20*B) (c : Setup) (P : ℕ) (ω : Inputs) :
    c.chargeList P w ω ≤ 2*joinBound P * budget c P B z ω := by
  have ht : Lattice.Valid z (20*B) 1 w :=
    ⟨(shifted_cost _ _ _).trans ((Nat.add_le_add_left h.valid.1 _).trans hz),h.valid.2⟩
  exact mul_le_mul_of_nonneg_left (ht.le_bestList (fun y => c.light_nonneg P y ω))
    (mul_nonneg (by norm_num) (joinBound_pos _).le)

end
end KPZ.Access
