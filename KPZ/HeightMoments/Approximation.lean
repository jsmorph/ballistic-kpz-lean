module

public import KPZ.HeightMoments.Lift
public import KPZ.HeightMoments.Exponential

@[expose] public section

namespace KPZ.HeightMoments

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields Intervals Barrier Real

variable {n : ℕ} {t : ℝ≥0} {ξ : Timeline} {D : Box} {P : Track} {p : List ℕ} {r : ℝ}

theorem Ordered.round (h : Ordered t ξ) (hf : Follows ξ D p P ⌊(t:ℝ)⌋₊)
    (hl : Low P 0 ⌊(t:ℝ)⌋₊ r) : Under t (ledger ξ D p) (r + 2*speed) := by
  intro a ha b hb hab
  rcases le_or_gt (b-a) 2 with hh|hh
  · have hs := h.monotone D p ha hb hab
    linarith only [hs,mul_le_mul_of_nonneg_left hh speed_pos.le,hl.nonneg (Nat.zero_le _)]
  let i := ⌈a⌉₊
  let j := ⌊b⌋₊
  have hi : (i:ℝ) < a+1 := Nat.ceil_lt_add_one (cuts_sub _ ha).1
  have hj : b < (j:ℝ)+1 := Nat.lt_floor_add_one b
  have hij : (i:ℝ) ≤ j := by linarith only [hh,hi,hj]
  have hjb : (j:ℝ) ≤ b := Nat.floor_le (cuts_sub _ hb).1
  have hjt := hjb.trans (cuts_sub _ hb).2
  have hs := h.monotone D p ha (cut_nat _ (hij.trans hjt)) (Nat.le_ceil a)
  have hu := h.monotone D p (cut_nat _ hjt) hb hjb
  have hj' : j ≤ ⌊(t:ℝ)⌋₊ := Nat.floor_mono (cuts_sub _ hb).2
  have hij' : i ≤ j := Nat.cast_le.mp hij
  have h₁ := (hf i j hij' hj').trans (hl i j (Nat.zero_le _) hij' hj')
  linarith only [hs,hu,h₁,mul_lt_mul_of_pos_left hi speed_pos,mul_lt_mul_of_pos_left hj speed_pos]

theorem Ordered.approximate (h : Ordered t ξ) :
    Z t ξ ≤ integerCost (units ⌊(t:ℝ)⌋₊ ξ) + 2*speed := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let ω := units ⌊(t:ℝ)⌋₊ ξ
  obtain ⟨A,Q,hq,h₀,h₁,hl⟩ := integer_path (show integerCost ω < integerCost ω+ε by linarith)
  obtain ⟨p,hp,hf⟩ := h.follow (Nat.floor_le t.coe_nonneg) hq h₀ h₁
  exact (Z_le ⟨A,p,hp,h.round hf hl⟩).trans_eq (by unfold ω; ring)

theorem Z_integrable (t : ℝ≥0) (f : ℝ → ℝ) (hf : Continuous f) :
    Integrable (fun ξ => f (Z t ξ)) process := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := speed*t)).exists_bound_of_continuousOn
    hf.continuousOn
  apply (integrable_const M).mono' (hf.measurable.comp (measurable_Z _)).aestronglyMeasurable
  filter_upwards [ordered t] with ξ h using hM _ ⟨Z_nonneg _ _,h.upper⟩

theorem vertical_exponential :
    ∃ z : ℝ, 0 < z ∧ z ≤ 1/2 ∧ ∀ t : ℝ≥0, 1 ≤ t →
      (∫ ξ, exp (z/beta t*Z t ξ) ∂process) ≤ exp speed*2 := by
  obtain ⟨z,hz,hz',h⟩ := integer_exponential
  refine ⟨z,hz,hz',fun t ht => ?_⟩
  let n := ⌊(t:ℝ)⌋₊
  have hn : 1 ≤ n := Nat.le_floor (by simpa using NNReal.coe_le_coe.mpr ht)
  have hn' := Nat.floor_le t.coe_nonneg
  have hβ := beta_mono (show (0:ℝ≥0) < n by positivity)
    (show (n:ℝ≥0) ≤ t by exact_mod_cast hn')
  have hz₀ := div_pos hz (beta_pos t)
  have hz₁ := div_le_div_of_nonneg_left hz.le (beta_pos _) hβ
  have hz₂ := (div_le_self hz.le (beta_one_le t)).trans hz'
  have hi := (units_law n).integrable_comp_of_integrable
    (exp_integrable n (div_nonneg hz.le (beta_pos n).le))
  have h₁ : (∫ ξ, exp (z/beta t*Z t ξ) ∂process) ≤
      ∫ ξ, exp speed*exp (z/beta n*integerCost (units n ξ)) ∂process := by
    apply integral_mono_ae (Z_integrable t (fun x => exp (z/beta t*x)) (by fun_prop)) (hi.const_mul _)
    filter_upwards [ordered t] with ξ hξ
    simp only [Function.comp_apply,← exp_add,exp_le_exp]
    have he : Z t ξ ≤ integerCost (units n ξ) + 2*speed := hξ.approximate
    linarith only [mul_le_mul_of_nonneg_left he hz₀.le,
      mul_le_mul_of_nonneg_right hz₁ (integer_bounds (units n ξ)).1,
      mul_le_mul_of_nonneg_right hz₂ speed_pos.le]
  rw [integral_const_mul,integral_preserving (units_law n)
    (show Measurable (fun ω => exp (z/beta n*integerCost (n := n) ω)) by fun_prop)] at h₁
  exact h₁.trans (mul_le_mul_of_nonneg_left (h n) (exp_pos _).le)

end
end KPZ.HeightMoments
