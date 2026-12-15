module

public import KPZ.Barrier.Cost

@[expose] public section

namespace KPZ.Barrier

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Real

theorem passage_stretched (h : 0 < loss (1/4)) :
    ∃ C : ℝ, 10 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → p < 1 → ∀ a : ℝ, 0 < a →
      ∀ᶠ n : ℕ in atTop, ∀ r : ℝ, (n:ℝ)^a ≤ r →
      ∀ (S : Box) (U : Set ℤ), S.Nonempty → S ⊆ band 0 ((n:ℝ)^2) →
      (grid 1 n).real {ω | ¬Passage ω S U r} ≤ p →
      ∀ u : ℝ, 1 ≤ u → (grid 1 n).real {ω | C*u*r < |cost S U ω|} ≤
        exp (-((1-p)/8)*u) + 3*barrierError a n := by
  obtain ⟨C,hC,ht⟩ := strip_stretched h
  refine ⟨C,hC,?_⟩
  intro p hp hp' a ha
  let q := p+(1-p)/2
  have hq : 0 ≤ q := by unfold q;linarith
  have hq' : q < 1 := by unfold q;linarith
  filter_upwards [ht q hq hq' a ha,outer_likely (half_pos (sub_pos.mpr hp')),
    eventually_ge_atTop 10] with n ht he hn r hr S U hS hs hf u hu
  rcases le_or_gt r n with hr'|hr'
  · obtain ⟨l,v,hD,hw⟩ := outer_width hn hr'
    have h₁ := ht r hr _ S U l v hD hw (outer_card hn) hS
      (outer_start hs) (crossing_prob hn hs hf he) u hu
    rw [show (1-q)/4=(1-p)/8 by unfold q;ring] at h₁
    apply le_trans _ h₁
    apply measureReal_mono _ (measure_ne_top _ _)
    intro ω hh
    rw [Set.mem_ofPred_eq,abs_of_nonneg (show 0 ≤ cost S U ω from capped_nonneg _ _)] at hh
    exact strip_cost_tail (hh.trans_le ((cost_le_stripCost (outer n) _ _ _).trans
      (le_abs_self _)))
  have h₂ : speed*n ≤ C*u*r :=
    mul_le_mul ((speed_ten.trans hC).trans (le_mul_of_one_le_right (by linarith) hu))
      hr'.le (by positivity) (mul_nonneg (by linarith) (zero_le_one.trans hu))
  have h₃ : {ω : Sample n | C*u*r < |cost S U ω|} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro ω hh
    rw [Set.mem_ofPred_eq,abs_of_nonneg (show 0 ≤ cost S U ω from capped_nonneg _ _)] at hh
    exact hh.not_ge ((capped_upper _ _).trans h₂)
  rw [h₃,measureReal_empty]
  unfold barrierError
  positivity

theorem passage_exponential (h : 0 < loss (1/4)) :
    ∃ C : ℝ, 10 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → p < 1 → ∀ a : ℝ, 0 < a → ∀ M : ℕ,
      ∀ᶠ n : ℕ in atTop, ∀ r : ℝ, (n:ℝ)^a ≤ r →
      ∀ (S : Box) (U : Set ℤ), S.Nonempty → S ⊆ band 0 ((n:ℝ)^2) →
      (grid 1 n).real {ω | ¬Passage ω S U r} ≤ p →
      ∀ u : ℝ, 1 ≤ u → (grid 1 n).real {ω | C*u*r < |cost S U ω|} ≤
        exp (-((1-p)/8)*u) + 3/(n:ℝ)^M := by
  obtain ⟨C,hC,h⟩ := passage_stretched h
  refine ⟨C,hC,?_⟩
  intro p hp hp' a ha M
  filter_upwards [h p hp hp' a ha,barrierError_small ha M] with n hn he r hr S U hS hs hf u hu
  apply (hn r hr S U hS hs hf u hu).trans
  rw [div_eq_mul_one_div (3:ℝ)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left he (by norm_num))

end
end KPZ.Barrier
