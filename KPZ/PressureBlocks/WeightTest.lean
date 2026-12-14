module

public import KPZ.PressureBlocks.Layers

@[expose] public section

namespace KPZ.PressureBlocks

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real
open scoped Witness

def chance (L : ℝ) := exp (-L-1)/4

theorem chance_pos (L : ℝ) : 0 < chance L := by unfold chance; positivity

theorem chance_le {L : ℝ} (hL : 0 ≤ L) : chance L ≤ 1 := by
  have h := exp_le_one_iff.mpr (by linarith : -L-1 ≤ 0)
  unfold chance
  linarith

variable {α ρ L θ ε p : ℝ} {S U : Set ℤ} {n : ℕ} {D : Box}

theorem chance_le_of_weight (he : L+2 ≤ θ*ε)
    (h : factor (-L) < ENNReal.ofReal (exp (-(θ*ε)) + exp (1/2)*p + exp (-L)/4)) :
    chance L ≤ p := by
  by_contra! hp
  apply h.not_ge
  apply ENNReal.ofReal_le_ofReal
  have hb : exp (-(θ*ε)) ≤ exp (-L)/3 := by
    apply (exp_monotone (show -(θ*ε) ≤ -L-2 by linarith)).trans
    rw [exp_sub]
    exact div_le_div_of_nonneg_left (exp_pos _).le (by norm_num) (by linarith [add_one_le_exp 2])
  have hc : exp (1/2) * p ≤ exp (-L)/4 := by
    apply (mul_le_mul_of_nonneg_left hp.le (exp_pos _).le).trans
    rw [chance,← mul_div_assoc,← exp_add]
    exact div_le_div_of_nonneg_right (exp_monotone (by linarith)) (by norm_num)
  linarith [exp_pos (-L)]

namespace Failure

theorem local_bound (hα : 0 < α) (hρ : 0 < ρ) (hθ : 0 < θ) :
    ∀ᶠ F in large α ρ, ∀ n : ℕ, n ≤ F.m → ∀ w : ℤ, (w:ℝ) ≤ F.W → LocalBound n w (θ/F.a) := by
  filter_upwards [moment_bound hα hρ hθ (2/θ) (by norm_num : 0 < (1:ℝ)/4)]
    with F h n hn w hw D i j
  apply (h _ hn D _ _ (Or.inl (short_cell hw i))).1.trans
  apply ENNReal.ofReal_le_ofReal
  rw [mul_div_cancel₀ _ hθ.ne']
  have hb : exp (-2) ≤ 1/3 := by
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 2])
  have hc : 3/2 * exp (1/2) ≤ exp 1 := by
    apply (mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (1/2)] :
      3/2 ≤ exp (1/2)) (exp_pos _).le).trans
    rw [← exp_add]
    norm_num
  have hd := mul_le_of_le_one_right (exp_pos (1/2)).le
    ((measureReal_mono (μ := law D n) (Set.subset_univ
      (crossing (cell w i) (cell w j) (2/θ*F.a))) (measure_ne_top _ _)).trans probReal_univ.le)
  linarith [add_one_le_exp 1]

variable {F : Failure α ρ}

theorem MomentBound.free_chance
    (h : F.MomentBound θ ε (exp (-L)/4)) (he : L+2 ≤ θ*ε)
    (hn : n ≤ F.m) (hS : Short S F.W)
    (hh : factor (-L) < meanFree D n (θ/F.a) S U) :
    chance L ≤ (law D n).real (crossing S U (ε*F.a)) :=
  chance_le_of_weight he (hh.trans_le (h _ hn _ _ _ (Or.inl hS)).1)

theorem MomentBound.fixed_chance
    (h : F.MomentBound θ ε (exp (-L)/4)) (he : L+2 ≤ θ*ε)
    (hn : n ≤ F.m) (hS : Short S F.W)
    (hh : factor (-L) < meanFixed D n (θ/F.a) S U) :
    chance L ≤ (clocks n).real (offers n S U (ε*F.a)) :=
  (chance_le_of_weight he (hh.trans_le (h _ hn _ _ _ (Or.inl hS)).2)).trans
    (direct_offer _ _ _ _ _)

theorem tilt_small (θ : ℝ) :
    ∀ᶠ F in large α ρ, θ/F.a*speed ≤ 1 := by
  filter_upwards [tendsto_a.eventually_ge_atTop (θ*speed)] with F h
  rwa [div_mul_eq_mul_div,div_le_iff₀ F.a_pos,one_mul]

end Failure

end
end KPZ.PressureBlocks
