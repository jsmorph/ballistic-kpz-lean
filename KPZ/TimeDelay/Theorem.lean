module

public import KPZ.TimeDelay.Delay

@[expose] public section

namespace KPZ.TimeDelay

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Set Calibration Fields Comparison.Endpoint Fields.Contact


theorem lemma_18_4 {α ε D : ℝ} (ha : 0 < α) (ha' : α < 1/2) (hε : 0 < ε) (hD : 1 ≤ D) :
    ∃ l : ℕ, 1 ≤ l ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℝ in atTop, ∀ᶠ t : ℝ≥0 in atTop,
      ∃ E F : Set Slice, MeasurableSet E ∧ MeasurableSet F ∧
        (clocks t).real E ≤ 1/N^10 ∧ (clocks (l*t)).real F ≤ 1/N^10 ∧
        ∀ ω ∉ E, ∀ η ∉ F,
        ∀ i : ℤ, |(i:ℝ)| ≤ D*N*realSpan α t →
        ∀ j : ℤ, |(j:ℝ)| ≤ D*N*realSpan α t →
          ∃ a b : ℕ, passageScore i j ω = ↑a ∧ passageScore i j η = ↑b ∧
            let q := (speed*t-a)/realScale α t
            q ≤ D*N → (speed*(l*(t:ℝ))-b)/realScale α t ≤ q + ε*max q 0 + C*log N^5 := by
  obtain ⟨l,hl,C,hC,h⟩ := sharp_delay ha ha' (zero_lt_one.trans_le hD)
  refine ⟨l,hl,C,hC,?_⟩
  filter_upwards [h,tendsto_log_atTop.eventually_ge_atTop 1] with N hn hlog
  filter_upwards [hn] with t ht
  obtain ⟨E,F,hE,hF,he,hf,hh⟩ := ht
  refine ⟨E,F,hE,hF,he,hf,?_⟩
  intro ω hω η hη i hi j hj
  obtain ⟨a,b,ha,hb,hab⟩ := hh ω hω η hη i hi j hj
  refine ⟨a,b,ha,hb,fun _ => hab.trans (add_le_add ?_ ?_)⟩
  · exact le_add_of_nonneg_right (mul_nonneg hε.le (le_max_right _ _))
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlog (by decide)) hC.le

end
end KPZ.TimeDelay
