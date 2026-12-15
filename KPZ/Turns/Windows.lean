module

public import KPZ.Turns.Sharp

@[expose] public section

namespace KPZ.Turns

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open PressureBlocks PressureBlocks.Dyad Fields Fields.Contact Calibration Real Barrier
open scoped Witness

variable {α δ η q M : ℝ} {T : ℕ}

theorem duration_expand {T J : ℕ} (h : T ≤ 2^J) (i : ℕ) :
    T*duration i ≤ duration (i+J) := by
  rw [duration,duration,pow_add,mul_comm]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem vertical (A : Setup α) (T : ℕ) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ i : ℕ in atTop, ∀ s : ℕ, δ*2^i ≤ (s:ℝ) → s ≤ T*duration i →
      ∀ x : ℤ, 1/2 ≤ (clocks s).real (offer s x x (K*amplitude α i)) := by
  obtain ⟨J,hJ⟩ := pow_unbounded_of_one_lt T (show (1:ℕ)<2 by decide)
  have hD := A.D_pos
  refine ⟨2*A.D*2^J,by positivity,?_⟩
  filter_upwards [(tendsto_add_atTop_nat J).eventually (A.cost
    (by positivity : 0 < δ/2^J))] with i hc s hs hs' x
  have hρ := A.rho
  have ha := angle_pos α (i+J)
  have hh := hc s (by rw [pow_add,mul_comm ((2:ℝ)^i),← mul_assoc,div_mul_cancel₀ _ (by positivity)]
                      exact hs) (hs'.trans (duration_expand hJ.le _))
    x x (by rw [sub_self,abs_zero]; positivity)
  apply hh.trans
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro ω ⟨D,k,hl,hk⟩
  exact ⟨D,k,hl,hk.trans_le (by
    rw [mul_assoc (2*A.D)]
    exact mul_le_mul_of_nonneg_left (A.growth_bound i J) (by positivity))⟩

theorem mean_of_offer (A : Setup α) (hT : 0 < T) (hδ : 0 < δ) (hq : 0 < q) (hM : 0 < M) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ i : ℕ in atTop, ∀ n : ℕ, δ*2^i ≤ (n:ℝ) → n ≤ T*duration i →
      ∀ y : ℤ, q ≤ (clocks n).real (offer n 0 y (M*amplitude α i)) →
      B n y ≤ K*amplitude α i := by
  obtain ⟨J,hJ⟩ := pow_unbounded_of_one_lt T (show (1:ℕ)<2 by decide)
  obtain ⟨R,hR,he⟩ := A.high_savings hT (by positivity : 0 < q/4)
  have hq' : 0 < min 1 (q/2) := by positivity
  obtain ⟨K,hK,h⟩ := mean_of_success A.hl (sub_nonneg.mpr (min_le_left 1 (q/2))) (by linarith)
  refine ⟨K*(M+2*(R+2^J)),by positivity,?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h _ A.alpha)
  have ht := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).const_mul_atTop hδ
  filter_upwards [he,ht.eventually_ge_atTop N] with i he hi n hn hn' y hy
  rw [← offers_singleton] at hy
  have ha := amplitude_pos α i
  have hr : R*amplitude α i ≤ (R+2^J)*amplitude α i :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) ha.le
  have h₂ := passage_chance n {0} {y} (M*amplitude α i) ((R+2^J)*amplitude α i)
  have h₃ := he n hn' {0} Set.univ (Or.inl (short_singleton (Dyad.radius_pos _ _).le _))
  have h₄ := he n hn' Set.univ {y} (Or.inr (short_singleton (Dyad.radius_pos _ _).le _))
  have hm : ∀ S U : Set Node, (grid 1 n).real (link S U (-((R+2^J)*amplitude α i))) ≤
      (grid 1 n).real (link S U (-(R*amplitude α i))) := by
    intro S U
    exact measureReal_mono (link_mono Set.Subset.rfl Set.Subset.rfl (neg_le_neg hr)) (measure_ne_top _ _)
  have hs : (grid 1 n).real
      {ω | ¬Passage ω {0} {y} (M*amplitude α i+2*((R+2^J)*amplitude α i))} ≤
      1-min 1 (q/2) := by
    change (grid 1 n).real {ω | Passage ω {0} {y} _}ᶜ ≤ _
    rw [probReal_compl_eq_one_sub (passage_measurable _ _ _)]
    linarith only [hy,h₂,(hm _ _).trans h₃,(hm _ _).trans h₄,min_le_right 1 (q/2)]
  have ha' := power_le_amplitude A.alpha (hn'.trans (duration_expand hJ.le _))
  have hp : (n:ℝ)^α ≤ M*amplitude α i+2*((R+2^J)*amplitude α i) := by
    apply (ha'.trans (A.growth_bound i J)).trans
    linarith only [hr,mul_pos hM ha,mul_pos hR ha]
  apply (hN n (Nat.cast_le.mp (hi.trans hn)) _ hp y hs).trans
  exact le_of_eq (by ring)

end
end KPZ.Turns
