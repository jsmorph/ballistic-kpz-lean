module

public import KPZ.Avoidance.Visits

@[expose] public section

namespace KPZ.Avoidance

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Comparison.Shape Intervals Comparison.Endpoint Comparison.Motion Fields HeightMoments

variable {a b σ s : ℝ}

theorem avoidance (ha : 0 ≤ a) (hab : a < b) (hb : b < 1)
    (hd : deriv loss a < deriv loss b) (hs : 0 < s) (hs' : s ≤ 1) (hσ : s < σ) :
    ∀ᶠ t : ℝ≥0 in atTop,
      Except process (2*exp (-((t:ℝ)^(s/80))/24)) (Slow t a b ((t:ℝ)^σ)) := by
  have hq : Cone b := ⟨ha.trans_lt hab,hb⟩
  have ht := NNReal.tendsto_coe_atTop.mpr (tendsto_id (α := ℝ≥0))
  filter_upwards [probability hq hs hs',ht.eventually (Bounds.eventually_avoids ha hab
    le_rfl hq hd hs),ht.eventually (eventually_gt_atTop 1)] with t hp hu ht
  let S := cuts t ∪ Set.range ((↑) : ℕ → ℝ)
  have hg : Grid S t := ⟨.inl (cut_zero t),.inl (cut_end t),fun k => .inr ⟨k,rfl⟩⟩
  have hc : S.Countable := (cuts_countable t).union (Set.countable_range _)
  apply (hp S hc hg).eventually
  filter_upwards [histories t] with ρ hρ hh
  refine slow hρ hq.pos (rpow_pos_of_pos (zero_lt_one.trans ht) s)
    (rpow_lt_rpow_of_exponent_lt ht hσ) ?_
  intro i j k e f hx h hl
  exact hu hh hx (h.mono Set.subset_union_left) hl

/-- Lemma 17.2, for every optimal word and all real cuts, including one-sided limits. -/
theorem lemma_17_2 (ha : 0 ≤ a) (hab : a < b) (hb : b < 1)
    (hd : deriv loss a < deriv loss b) (hσ : 0 < σ) :
    ∃ γ C c : ℝ, 0 < γ ∧ 0 < C ∧ 0 < c ∧ ∀ t : ℝ≥0,
      process.real {ρ | ¬ Slow t a b ((t:ℝ)^σ) ρ} ≤ C*exp (-c*(t:ℝ)^γ) := by
  let s := min (σ/2) 1
  have hs : 0 < s := lt_min (by positivity) zero_lt_one
  have hst : s < σ := (min_le_left _ _).trans_lt (by linarith : σ/2 < σ)
  obtain ⟨T,hT⟩ := eventually_atTop.mp (avoidance ha hab hb hd hs (min_le_right _ _) hst)
  let γ := s/80
  have hγ : 0 < γ := by positivity
  let C := max 2 (exp ((T:ℝ)^γ / 24))
  refine ⟨γ,C,1/24,hγ,lt_of_lt_of_le (by norm_num) (le_max_left _ _),by norm_num,?_⟩
  intro t
  rcases le_total T t with ht|ht
  · rw [show -(1/24)*(t:ℝ)^γ = -((t:ℝ)^(s/80))/24 by unfold γ; ring]
    exact (hT t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)
  apply measureReal_le_one.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le)
  rw [← exp_add,one_le_exp_iff]
  linarith only [rpow_le_rpow t.coe_nonneg (NNReal.coe_le_coe.mpr ht) hγ.le]

end
end KPZ.Avoidance
