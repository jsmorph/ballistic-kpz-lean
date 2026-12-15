module

public import KPZ.Centered.Classification
public import KPZ.PressureBlocks.ReturnNorm

@[expose] public section

namespace KPZ.Centered

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields Fields.Contact PressureBlocks PressureBlocks.Dyad Barrier Real

namespace Regime

variable (R : Regime)

theorem barrier_scale :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ x : ℤ,
      ∃ r : ℝ, (n:ℝ)^R.α ≤ r ∧ r ≤ C*(B n x+beta n) ∧
        (speed*n ≤ r ∨ (grid 1 n).real {ω | ¬Passage ω {0} {x} r} ≤ 3/4) := by
  obtain ⟨U,hU,hh⟩ := R.A.high_savings (by norm_num : 0 < (2:ℕ)) (by norm_num : (0:ℝ)<1/8)
  obtain ⟨I,hI⟩ := eventually_atTop.mp (R.envelope.and hh)
  have hk := zero_lt_one.trans_le R.hK
  let C := 2 + 2*exp 1 + 2*(U+1)*R.K
  have hC : 2 ≤ C := by
    unfold C
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  refine ⟨C,by linarith,?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ≥0)).eventually (dyadic_time I),
    eventually_gt_atTop 0] with n ht hn x
  obtain ⟨i,hi,h₁,h₂⟩ := ht
  rw [NNReal.coe_natCast] at h₁ h₂
  obtain ⟨hb,hs⟩ := hI i hi
  have h₃ : n ≤ 2*duration i := by
    rw [← Nat.cast_le (α := ℝ)]
    simpa using h₂
  have h₄ : amplitude R.α i ≤ R.K * beta n := hb.trans (mul_le_mul_of_nonneg_left
    (beta_mono (by positivity) (by exact_mod_cast h₁)) hk.le)
  have h₅ : (n:ℝ)^R.α ≤ 2*amplitude R.α i := by
    apply le_trans _ (slow_growth (R.A.half.trans (by norm_num)) i)
    exact power_le_amplitude R.A.alpha (by simpa [duration,pow_succ'] using h₃)
  let a := 2*(B n x + beta n*exp 1)
  let b := U * amplitude R.α i
  let r := a+2*b+2*amplitude R.α i
  have ha : 0 < a := by
    have := B_nonneg n x
    have := beta_pos n
    unfold a
    positivity
  have hm := amplitude_pos R.α i
  have hb' : 0 < b := mul_pos hU hm
  refine ⟨r,h₅.trans (le_add_of_nonneg_left (by positivity)),?_,?_⟩
  · unfold r a b C
    linarith only [mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ U+1),
      mul_nonneg (show 0 ≤ 2*exp 1 + 2*(U+1)*R.K by positivity) (B_nonneg n x),
      beta_pos n]
  rcases le_or_gt (speed*n) r with h|h
  · exact Or.inl h
  right
  have h₆ := offer_half (x := 0) (y := x) (t := n) (by positivity) ha
    (by rw [NNReal.coe_natCast];unfold r at h;linarith) (by rw [sub_zero]; unfold a;linarith)
  rw [← offers_singleton] at h₆
  have h₇ := passage_chance n {0} {x} a b
  have h₈ := hs n h₃ {0} Set.univ (Or.inl (short_singleton (Dyad.radius_pos _ _).le _))
  have h₉ := hs n h₃ Set.univ {x} (Or.inr (short_singleton (Dyad.radius_pos _ _).le _))
  have h₁₀ : (grid 1 n).real {ω | Passage ω {0} {x} (a+2*b)} ≤
      (grid 1 n).real {ω | Passage ω {0} {x} r} :=
    measureReal_mono (fun _ hh => Passage.mono hh (le_add_of_nonneg_right (by positivity)))
  change (grid 1 n).real {ω | Passage ω {0} {x} r}ᶜ ≤ _
  rw [probReal_compl_eq_one_sub (passage_measurable _ _ _)]
  unfold b at *
  linarith only [h₆,h₇,h₈,h₉,h₁₀]

theorem integer_upper :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ u : ℝ, 1 ≤ u → ∀ x : ℤ,
      (clocks n).real {ω | C*u*(B n x+beta n) < Q0 n 0 x ω} ≤
        exp (-u) + 3*barrierError R.α n := by
  obtain ⟨C,hC,h⟩ := R.barrier_scale
  obtain ⟨D,hD,hb⟩ := passage_stretched R.A.hl
  have hD' : 0 < D := by linarith
  have hC' : 0 < C := by linarith
  refine ⟨32*D*C,by nlinarith,?_⟩
  filter_upwards [h,hb (3/4) (by norm_num) (by norm_num) _ R.A.alpha]
    with n h hb u hu x
  obtain ⟨r,hr,hr',hf⟩ := h x
  have hu' : 0 < u := by linarith
  have hr₀ : 0 ≤ r := (by positivity : 0 ≤ (n:ℝ)^R.α).trans hr
  have hh : D*(32*u)*r ≤ 32*D*C*u*(B n x+beta n) := by
    linarith only [mul_le_mul_of_nonneg_left hr' (by positivity : 0 ≤ D*(32*u))]
  rcases hf with hf|hf
  · have hp : 1 ≤ D*(32*u) :=
      one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    have he : {ω | 32*D*C*u*(B n x+beta n) < Q0 n 0 x ω} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro ω hw
      apply (show 32*D*C*u*(B n x+beta n) < Q0 n 0 x ω from hw).not_ge
      apply le_trans _ ((hf.trans (le_mul_of_one_le_left hr₀ hp)).trans hh)
      rw [Q0,NNReal.coe_natCast]
      exact sub_le_self _ (score0_nonneg _ _ _)
    rw [he,measureReal_empty]
    unfold barrierError
    positivity
  have he := hb r hr {0} {x} (Finset.singleton_nonempty _) (by simp)
    (by simpa using hf) (32*u) (by linarith)
  rw [Finset.coe_singleton,show -((1-3/4)/8)*(32*u) = -u by ring] at he
  have hm : MeasurePreserving (slab 0 n) (grid 1 n) (clocks n) := by
    simpa using slab_law (Nat.zero_le n) le_rfl
  rw [← hm.measureReal_preimage (measurableSet_lt measurable_const (measurable_Q0 _ _ _)).nullMeasurableSet]
  apply le_trans _ he
  apply real_mono_ae
  filter_upwards [hm.quasiMeasurePreserving.ae (finite_depth _)] with ω hd hω
  exact hh.trans_lt (lt_of_lt_of_le hω ((score_le_cost (hd _)).trans (le_abs_self _)))

end Regime

end
end KPZ.Centered
