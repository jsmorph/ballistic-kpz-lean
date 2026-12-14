module

public import KPZ.Calibration.CellBound
public import KPZ.Calibration.Pressure

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Calibration

def excessRange (m : ℕ) (n N : ℝ≥0) (C u : ℝ) : Set Slice :=
  {ω | ∃ (x y : ℤ) (k : ℕ), x ∈ cell m 0 ∧ passageScore x y ω = ↑k ∧
    C * (N + u + max 0 ((speed * (N*n : ℝ≥0) - (k : ℝ)) / beta n)) < |(y : ℝ) - x| / m}

def RangeControl (m : ℝ≥0 → ℕ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n in atTop, ∀ N : ℝ≥0, 1 ≤ N → ∀ u : ℝ, 1 ≤ u →
    (clocks (N*n)).real (excessRange (m n) n N C u) ≤ C * exp (-u)

theorem excessRange_measurable (m : ℕ) (n N : ℝ≥0) (C u : ℝ) :
    MeasurableSet (excessRange m n N C u) := by
  simp only [excessRange,Set.ofPred_exists]
  exact MeasurableSet.iUnion fun x => MeasurableSet.iUnion fun y =>
    MeasurableSet.iUnion fun k => (measurableSet_setOfPred.mpr measurable_const).inter
      ((passageScore_measurable x y k).inter (measurableSet_setOfPred.mpr measurable_const))

theorem cell_displacement {m : ℕ} (hm : 0 < m) {x y j : ℤ}
    (hx : x ∈ cell m 0) (hy : y ∈ cell m j) :
    |(j : ℝ)| - 1 ≤ |(y : ℝ) - x| / m := by
  rw [cell,Finset.mem_Ico,zero_mul,zero_add] at hx
  rw [cell,Finset.mem_Ico] at hy
  have h1 : (0 : ℝ) ≤ x := by exact_mod_cast hx.1
  have h2 : (x : ℝ) < m := by exact_mod_cast hx.2
  have h3 : (j : ℝ)*m ≤ y := by exact_mod_cast hy.1
  have h4 : (y : ℝ) < j*m + (m : ℝ) := by exact_mod_cast hy.2
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < m)]
  rcases le_total 0 (j : ℝ) with hj|hj
  · rw [abs_of_nonneg hj]
    linarith [le_abs_self ((y : ℝ)-x)]
  · rw [abs_of_nonpos hj]
    linarith [neg_le_abs ((y : ℝ)-x)]

theorem range_cost {m : ℕ} (hm : 0 < m) {n N : ℝ≥0} {C u : ℝ} (hC : 0 ≤ C) (hu : 0 ≤ u)
    {j x y : ℤ} {k : ℕ} {ω : Slice} (hx : x ∈ cell m 0) (hy : y ∈ cell m j)
    (hk : passageScore x y ω = ↑k) (hj : C * (N + u + u) < |(j : ℝ)| - 1)
    (hω : ω ∉ excessRange m n N C u) :
    u ≤ (speed * (N*n : ℝ≥0) - (k : ℝ)) / beta n := by
  by_contra! h
  apply hω
  refine ⟨x,y,k,hx,hk,?_⟩
  apply lt_of_le_of_lt _ (hj.trans_le (cell_displacement hm hx hy))
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (max_le hu h.le)) hC

private theorem weighted_square (a b : ℝ) : exp a ≤ exp (-b) * exp (2*a) + exp b := by
  rcases le_total a b with h|h
  · exact (exp_monotone h).trans (le_add_of_nonneg_left (by positivity))
  rw [← exp_add]
  exact (exp_monotone (by linarith : a ≤ -b+2*a)).trans (le_add_of_nonneg_right (exp_pos _).le)

theorem cell_bound_outside {m : ℕ} (hm : 0 < m) {n N : ℝ≥0} {C u b z : ℝ}
    (hC : 0 ≤ C) (hz : 0 ≤ z) (hb : 2*b ≤ u) (hb' : b ≤ z*u) {j : ℤ}
    {E : Set Slice} (he : MeasurableSet E) (hp : (clocks (N*n)).real E ≤ C * exp (-u))
    (hcost : ∀ {ω : Slice} {x y : ℤ} {k : ℕ}, ω ∉ E → x ∈ cell m 0 → y ∈ cell m j →
      passageScore x y ω = ↑k → u ≤ (speed * (N*n : ℝ≥0) - (k : ℝ)) / beta n) :
    CellBound m (z/beta n) (N*n) j
      (exp (-b) * (1 + C + cellMGF m (2*z/beta n) (N*n))) := by
  let G := cellWeight m 0 (2*z/beta n) (N*n)
  have hG : Integrable G (clocks (N*n)) :=
    cellWeight_integrable hm _ (div_nonneg (by positivity) (beta_pos n).le) _
  have hI : Integrable (E.indicator fun _ => exp b) (clocks (N*n)) :=
    (integrable_const _).indicator he
  have hA : Integrable (fun ω => exp (-b) * (1 + G ω)) (clocks (N*n)) :=
    ((integrable_const (1 : ℝ)).add hG).const_mul _
  let F (ω : Slice) := exp (-b) * (1 + G ω) + E.indicator (fun _ => exp b) ω
  refine ⟨F,hA.add hI,?_,?_,?_⟩
  · intro ω
    exact add_nonneg (mul_nonneg (exp_pos _).le (add_nonneg zero_le_one (exp_pos _).le))
      (Set.indicator_nonneg (fun _ _ => (exp_pos _).le) _)
  · have h1 := mul_le_mul_of_nonneg_right hp (exp_pos b).le
    rw [mul_assoc,← exp_add] at h1
    have h2 := h1.trans (mul_le_mul_of_nonneg_left
      (exp_monotone (by linarith : -u + b ≤ -b)) hC)
    unfold F
    rw [integral_add hA hI,
      integral_const_mul,integral_add (integrable_const _) hG,integral_const,probReal_univ,
      one_smul,integral_indicator_const _ he,smul_eq_mul]
    change exp (-b) * (1 + cellMGF m (2*z/beta n) (N*n)) +
      (clocks (N*n)).real E * exp b ≤ _
    exact le_trans (add_le_add le_rfl h2) (by apply le_of_eq; ring)
  filter_upwards [finite_depth (N*n)] with ω hd
  intro x y k hx hy hk
  unfold F
  by_cases h : ω ∈ E
  · rw [Set.indicator_of_mem h]
    have hl := ((passageScore_eq.mp hk).le_seed (hd x)).trans (seed_le_cellMax hx ω)
    apply le_trans (exp_monotone (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (Nat.cast_le.mpr hl) _) (div_nonneg hz (beta_pos n).le)))
    apply le_trans (weighted_square _ b)
    apply add_le_add _ le_rfl
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    unfold G cellWeight
    rw [← mul_assoc,← mul_div_assoc]
    exact le_add_of_nonneg_left zero_le_one
  rw [Set.indicator_of_notMem h,add_zero]
  apply le_trans _ (le_mul_of_one_le_right (exp_pos _).le
    (le_add_of_nonneg_right (show 0 ≤ G ω from (exp_pos _).le)))
  have hr := hcost h hx hy hk
  rw [exp_le_exp,div_mul_eq_mul_div,mul_div_assoc]
  rw [← neg_sub,neg_div,mul_neg,neg_le_neg_iff]
  exact hb'.trans (mul_le_mul_of_nonneg_left hr hz)

theorem distant_bound {m : ℕ} (hm : 0 < m) {n N : ℝ≥0} {C u b z : ℝ}
    (hC : 0 ≤ C) (hu : 0 ≤ u) (hz : 0 ≤ z) (hb : 2*b ≤ u) (hb' : b ≤ z*u)
    {j : ℤ} (hj : C * (N + u + u) < |(j : ℝ)| - 1)
    (hp : (clocks (N*n)).real (excessRange m n N C u) ≤ C * exp (-u)) :
    CellBound m (z/beta n) (N*n) j
      (exp (-b) * (1 + C + cellMGF m (2*z/beta n) (N*n))) := by
  exact cell_bound_outside hm hC hz hb hb' (excessRange_measurable _ _ _ _ _) hp
    (fun h hx hy hk => range_cost hm hC hu hx hy hk hj h)

theorem RangeControl.far {m : ℝ≥0 → ℕ} (h : RangeControl m) {z : ℝ} (hz : 0 < z) :
    ∃ a C : ℝ, 0 < a ∧ 1 ≤ C ∧ ∀ᶠ n in atTop, 0 < m n → ∀ N : ℝ≥0, 1 ≤ N →
      ∀ j : ℤ, 4*C*(N+1) < |(j : ℝ)| →
      CellBound (m n) (z/beta n) (N*n) j
        (exp (-(a*|(j : ℝ)|)) * (1 + C + cellMGF (m n) (2*z/beta n) (N*n))) := by
  obtain ⟨C,hC,hp⟩ := h
  have hc := zero_lt_one.trans_le hC
  let a := min (1/2) z / (4*C)
  refine ⟨a,C,by unfold a; positivity,hC,?_⟩
  filter_upwards [hp] with n hn
  intro hm N hN j hj
  let u := |(j : ℝ)| / (4*C)
  have hu : 1 ≤ u := by
    apply (one_le_div (by positivity : 0 < 4*C)).mpr
    linarith [mul_nonneg hc.le N.coe_nonneg]
  have he : a*|(j : ℝ)| = min (1/2) z * u := by unfold a u; ring
  apply distant_bound hm hc.le (zero_le_one.trans hu) hz.le _ _ _ (hn N hN u hu)
  · rw [he]
    have h := mul_le_mul_of_nonneg_right (min_le_left (1/2) z) (zero_le_one.trans hu)
    linarith
  · rw [he]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (zero_le_one.trans hu)
  · have he' : u * (4*C) = |(j : ℝ)| := div_mul_cancel₀ _ (by positivity)
    linarith [mul_nonneg hc.le N.coe_nonneg]

end Calibration

end
end KPZ
