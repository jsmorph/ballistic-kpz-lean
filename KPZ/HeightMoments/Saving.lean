module

public import KPZ.Centered.Theorem
public import KPZ.Fields.Relative
public import KPZ.Response.VerticalSaving

@[expose] public section

namespace KPZ.HeightMoments

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields ProbabilityTheory Real

variable {t T : ℝ≥0} {H : ℝ} {ω : Slice}

theorem score_of_leg {k : ℕ} {D : Box} (hd : FiniteDepth ω 0)
    (h : Leg (ω D) 0 0 k) : (k:ℝ) ≤ score0 0 0 ω := by
  obtain ⟨l,hl,hk⟩ := Intervals.score_above ((Reversal.score_threshold hd).mpr ⟨D,h⟩)
  rw [score0_eq hl]
  exact Nat.cast_le.mpr hk

theorem singleton_leg (r : History) (hr : ∀ x ∈ r, x = 0) :
    Leg r 0 0 r.length := by
  induction r with
  | nil => exact Leg.wait _ _
  | cons x r ih =>
    obtain rfl := hr x List.mem_cons_self
    obtain ⟨w,hp,he,hs⟩ := ih (fun x hx => hr x (List.mem_cons_of_mem _ hx))
    exact ⟨.stay :: w,.act .stay hp,he,by simp [score,Move.reward];omega⟩

theorem bounded_saving (hH : 0 < H) (T : ℝ≥0) :
    ∃ p : ℝ, 0 < p ∧ ∀ t : ℝ≥0, 1 ≤ t → t ≤ T →
      p ≤ (clocks t).real {ω | speed*t+H*beta t ≤ score0 0 0 ω} := by
  obtain ⟨N,hN⟩ := exists_nat_gt (speed*T+H*beta T)
  refine ⟨exp (-(T:ℝ))/N.factorial,by positivity,fun t ht ht' => ?_⟩
  have h₁ : speed*t+H*beta t ≤ N := (add_le_add
    (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht') speed_pos.le)
    (mul_le_mul_of_nonneg_left (beta_mono (zero_lt_one.trans_le ht) ht') hH.le)).trans hN.le
  have h₂ : exp (-(T:ℝ))/N.factorial ≤ (poissonMeasure t).real {N} := by
    rw [poissonMeasure_real_singleton]
    exact div_le_div_of_nonneg_right ((exp_monotone (neg_le_neg
      (NNReal.coe_le_coe.mpr ht'))).trans (le_mul_of_one_le_right (exp_pos _).le
        (one_le_pow₀ (by exact_mod_cast ht)))) (by positivity)
  rw [← (single_clock 0 t).measureReal_preimage (measurableSet_singleton N).nullMeasurableSet]
    at h₂
  refine h₂.trans (PressureBlocks.real_mono_ae ?_)
  filter_upwards [clocks_consistent t,finite_depth t] with ω hc hd h
  change best (ω {0}) 0 = N at h
  obtain ⟨w,hp,he⟩ := best_attained (ω {0}) 0
  have hl : N ≤ (ω {0}).length := by
    have := decision_bound 0 w
    have := hp.length_le
    omega
  exact h₁.trans ((Nat.cast_le.mpr hl).trans (score_of_leg (hd 0)
    (singleton_leg _ fun x hx => Finset.mem_singleton.mp (Barrier.in_view hc hx))))

theorem saving (hH : 0 < H) :
    ∃ p : ℝ, 0 < p ∧ ∀ t : ℝ≥0, 1 ≤ t →
      p ≤ (clocks t).real {ω | speed*t+H*beta t ≤ score0 0 0 ω} := by
  have hk := local_of_growth angular_contraction Centered.tail beta_growth
    (by norm_num : (0.99:ℝ) < 1)
  obtain ⟨p,hp,hs⟩ := Response.Force.vertical beta_growth hk angular_contraction hH
  obtain ⟨T,hT⟩ := eventually_atTop.mp hs
  obtain ⟨q,hq,he⟩ := bounded_saving hH T
  refine ⟨min p q,by positivity,fun t ht => ?_⟩
  rcases le_total t T with hu|hu
  · exact (min_le_right _ _).trans (he t ht hu)
  refine ((min_le_left _ _).trans (hT t hu)).trans (PressureBlocks.real_mono_ae ?_)
  filter_upwards [finite_depth t] with ω hd hω
  obtain ⟨w,hw,he',hs'⟩ := hω
  obtain ⟨B,hB⟩ := hw.exists
  exact hs'.trans (score_of_leg (hd 0) (D := B) ⟨w,hB,he',le_rfl⟩)

end
end KPZ.HeightMoments
