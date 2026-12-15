module

public import KPZ.PressureBlocks.ReturnCost

@[expose] public section

namespace KPZ.PressureBlocks

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real Barrier

namespace Dyad

variable {α : ℝ}

theorem power_le_amplitude (hα : 0 < α) {i n : ℕ} (hn : n ≤ duration i) :
    (n:ℝ)^α ≤ amplitude α i := by
  apply le_trans (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hn) hα.le)
  rw [cast_duration,← rpow_natCast_mul (by norm_num),mul_comm (i:ℝ),
    rpow_mul_natCast (by norm_num)]
  have h := (le_mul_of_one_le_right (by positivity :
    0 ≤ ((2:ℝ)^α)^i) (amplitude_one α 0)).trans (growth α 0 i)
  simpa using h

theorem expected_le_norm {n : ℕ} {M : ℝ} (h : Response.NormBound (grid 1 n) (cost {0} {0}) 2 M) :
    expected n ≤ M := by
  have hm : MeasurePreserving (slab 0 n) (grid 1 n) (clocks n) := by
    simpa using (slab_law (Nat.zero_le n) le_rfl)
  rw [expected,← integral_preserving hm (positive_measurable _)]
  apply le_trans _ (abs_le.mp (h.mean (by norm_num))).2
  apply integral_mono_ae (hm.integrable_comp_of_integrable (positive_integrable _))
    (h.finite.integrable (by norm_num))
  filter_upwards [hm.quasiMeasurePreserving.ae (finite_depth n)] with ω hd
  exact max_le (score_le_cost (hd _)) (capped_nonneg _ _)

namespace Setup

theorem cost_norm (A : Setup α) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ i : ℕ in atTop, ∀ n : ℕ,
      1/2*2^i ≤ (n:ℝ) → n ≤ duration i → ∀ x : ℤ,
      |(x:ℝ)| ≤ A.ρ*n*angle α i → Response.NormBound (grid 1 n) (Barrier.cost {0} {x}) p (M*amplitude α i) := by
  obtain ⟨R,hR,he⟩ := A.high_savings Nat.one_pos (by norm_num : (0:ℝ)<1/8)
  obtain ⟨K,hK,h⟩ := signed_barrier A.hl hp hp'
    (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)
  have hd := A.D_pos
  refine ⟨K*(2*A.D+2*R),by positivity,?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h _ A.alpha)
  have ht := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).const_mul_atTop
    (show (0:ℝ)<1/2 by norm_num)
  filter_upwards [A.cost (show (0:ℝ)<1/2 by norm_num),he,ht.eventually_ge_atTop N]
    with i ha he hi n hn hn' x hx
  let a := amplitude α i
  have h₁ := ha n hn hn' 0 x (by simpa)
  rw [← offers_singleton] at h₁
  have h₂ := passage_chance n {0} {x} (2*A.D*a) (R*a)
  have h₃ := he n (by simpa) {0} Set.univ
    (Or.inl (short_singleton (radius_pos _ _).le _))
  have h₄ := he n (by simpa) Set.univ {x}
    (Or.inr (short_singleton (radius_pos _ _).le _))
  have hs : (grid 1 n).real {ω | ¬Passage ω {0} {x} (2*A.D*a+2*(R*a))} ≤ 3/4 := by
    change (grid 1 n).real {ω | Passage ω {0} {x} (2*A.D*a+2*(R*a))}ᶜ ≤ _
    rw [probReal_compl_eq_one_sub (passage_measurable _ _ _)]
    unfold a at *
    linarith only [h₁,h₂,h₃,h₄]
  have ht : (n:ℝ)^α ≤ 2*A.D*a+2*(R*a) := by
    apply (power_le_amplitude A.alpha hn').trans
    have ha : 0 < a := amplitude_pos _ _
    change a ≤ _
    exact (le_mul_of_one_le_left ha.le (by linarith [A.hD])).trans (le_add_of_nonneg_right
      (by positivity))
  have hb := hN n (Nat.cast_le.mp (hi.trans hn)) _ ht {0} {x} (Finset.singleton_nonempty _)
    (by simp) (by simpa using hs)
  rw [Finset.coe_singleton] at hb
  rw [mul_assoc K,add_mul,mul_assoc 2 R]
  exact hb

theorem mean_and_square (A : Setup α) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ i : ℕ in atTop,
      expected (2^i) ≤ M*amplitude α i ∧
      (∫ ω, positive (2^i) ω ^ 2 ∂clocks (2^i)) ≤ (M*amplitude α i)^2 := by
  obtain ⟨M,hM,h⟩ := A.cost_norm (p := 2) (by norm_num) (by norm_num)
  refine ⟨M,hM,?_⟩
  filter_upwards [h] with i h
  have hh := h (duration i) (by
      rw [cast_duration]
      exact mul_le_of_le_one_left (by positivity) (by norm_num)) le_rfl 0 (by
      have hρ := A.rho
      have ha := angle_pos α i
      rw [Int.cast_zero,abs_zero]
      positivity)
  simpa only [coe_duration] using And.intro (expected_le_norm hh) (square_of_norm hh)


def deficit (J i : ℕ) := expected (2^(i+J)) / (2:ℝ)^i

theorem deficit_nn (J i : ℕ) : 0 ≤ deficit J i :=
  div_nonneg (expected_nn _) (by positivity)

theorem growth_bound (A : Setup α) (i J : ℕ) :
    amplitude α (i+J) ≤ 2^J * amplitude α i := by
  induction J with
  | zero => simp
  | succ J ih =>
    apply (slow_growth (A.half.trans (by norm_num)) (i+J)).trans
    rw [pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (by norm_num)

theorem deficit_drop (A : Setup α) :
    ∃ (J : ℕ) (M c : ℝ), 0 < M ∧ 0 < c ∧ ∀ᶠ i : ℕ in atTop,
      deficit J i ≤ M*price α i ∧ (Near α i → deficit J (i+1) ≤ deficit J i - c*price α i) := by
  obtain ⟨J,p,hp,hs⟩ := A.return_saving
  obtain ⟨K,hK,hm⟩ := A.mean_and_square
  let M := K*2^J
  have hM : 0 < M := by unfold M; positivity
  obtain ⟨c,hc,h⟩ := strict_drop hp hM
  refine ⟨J,M,c/2,hM,half_pos hc,?_⟩
  filter_upwards [hs,(tendsto_add_atTop_nat J).eventually hm] with i hs hm
  have ha : K*amplitude α (i+J) ≤ M*amplitude α i := by
    unfold M
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (A.growth_bound i J) hK.le
  constructor
  · rw [deficit,price,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hm.1.trans ha) (by positivity)
  intro hi
  have hp' := hs hi
  rw [coe_duration] at hp'
  have hd := h _ _ (amplitude_pos _ _) hp' (hm.2.trans
    (pow_le_pow_left₀ (mul_pos hK (amplitude_pos _ _)).le ha 2))
  rw [← two_mul,← pow_succ',show i+J+1=i+1+J by omega] at hd
  rw [deficit,deficit,price,pow_succ' (2:ℝ) i,← mul_div_assoc,← sub_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ (2:ℝ)^i)]

end Setup
end Dyad

end
end KPZ.PressureBlocks
