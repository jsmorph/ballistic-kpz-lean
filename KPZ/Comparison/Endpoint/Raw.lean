module

public import KPZ.Comparison.Endpoint.Basic

@[expose] public section

namespace KPZ.Comparison.Endpoint

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals

variable {b : Bool} {M T t u : ℝ≥0} {x y z : ℤ} {ω η ξ : Slice}
  {A C D H P α c E F G a p q δ r : ℝ}

def Raw (b : Bool) (x : ℤ) (r : ℝ) (ω : Slice) :=
  ∀ y : ℤ, ∀ k : ℕ, scoreAt b ω x y = ↑k → |(y : ℝ)-x|+k ≤ r

theorem Raw.travel (h : Raw b x r ω) (hy : reaches b ω x y) : |(y : ℝ)-x| ≤ r := by
  obtain ⟨k,hk⟩ := hy.exists
  exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (h _ _ hk)

theorem Raw.bound (h : Raw b x r ω) (hr : 0 ≤ r) (t : ℝ≥0) (y : ℤ) :
    -r ≤ cost b t ω x y := by
  have hh : (((scoreAt b ω x y).unbotD 0 : ℕ) : ℝ) ≤ r := by
    cases he : scoreAt b ω x y using WithBot.recBotCoe with
    | bot => simpa using hr
    | coe k => simpa using (le_add_of_nonneg_left (abs_nonneg _)).trans (h y k he)
  unfold cost
  linarith only [hh,mul_nonneg speed_pos.le t.coe_nonneg]

theorem raw_forward (x : ℤ) (r : ℝ) (t : ℝ≥0) :
    Except (clocks t) (exp (3*exp 1*t-r)) (Raw false x r) := by
  apply le_trans _ ((ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((word_bound t x ⌈r⌉₊).trans (min_le_right _ _))).trans
    ((ENNReal.toReal_ofReal (exp_pos _).le).le.trans
      (exp_monotone (sub_le_sub_left (Nat.le_ceil _) _))))
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hn
  unfold Raw at hn
  push Not at hn
  obtain ⟨y,k,hk,h⟩ := hn
  obtain ⟨B,w,hw,he,hs⟩ := score_has_path hk
  refine ⟨B,w,hw,?_⟩
  have he' := decision_bound x w
  rw [he,hs] at he'
  apply le_trans _ he'
  apply Nat.ceil_le.mpr
  simpa using h.le

theorem raw_backward (x : ℤ) (r : ℝ) (t : ℝ≥0) :
    Except (clocks t) (3*exp (3*exp 1*t-(r-1))) (Raw true x r) := by
  have he (a : ℤ) := (raw_forward a (r-1) t).pull (reverse_clocks t)
  apply (((he (x-1)).and (he x)).and (he (x+1))).mono (by ring_nf; exact le_rfl)
    |>.eventually
  filter_upwards [score_reversal t] with ω hw
  rintro ⟨⟨hl,hc⟩,hr⟩ y k hk
  change passageScore y x ω = ↑k at hk
  have h : ((k+1 : ℕ) : WithBot ℕ) ≤ prospectiveScore x y (reverse ω) := by
    rw [← hw,prospectiveScore,le_max_iff,le_max_iff,Reversal.one_more,hk]
    exact .inl (.inr (by simp))
  rw [prospectiveScore,le_max_iff,le_max_iff,Reversal.one_more] at h
  rcases h with (h | h) | h
  · obtain ⟨l,hh,hk⟩ := score_above h
    have he := hl y l hh
    rw [Int.cast_sub,Int.cast_one] at he
    have h₁ := (abs_le.mp (le_sub_iff_add_le.mpr he))
    apply le_sub_iff_add_le.mp
    apply abs_le.mpr
    constructor <;> linarith only [h₁,show (k:ℝ) ≤ l by exact_mod_cast Nat.le_of_succ_le hk]
  · obtain ⟨l,hh,hk⟩ := score_above h
    linarith only [hc y l hh,show (k:ℝ) ≤ l by exact_mod_cast (show k ≤ l by omega)]
  · obtain ⟨l,hh,hk⟩ := score_above h
    have he := hr y l hh
    rw [Int.cast_add,Int.cast_one] at he
    have h₁ := (abs_le.mp (le_sub_iff_add_le.mpr he))
    apply le_sub_iff_add_le.mp
    apply abs_le.mpr
    constructor <;> linarith only [h₁,show (k:ℝ) ≤ l by exact_mod_cast Nat.le_of_succ_le hk]

theorem raw (b : Bool) (x : ℤ) (r : ℝ) (t : ℝ≥0) :
    Except (clocks t) (3*exp 1*exp (-r)) (Raw b x (3*exp 1*t+r)) := by
  cases b
  · apply (raw_forward _ _ _).mono
    rw [show 3*exp 1*t-(3*exp 1*t+r) = -r by ring]
    exact le_mul_of_one_le_left (exp_pos _).le (by linarith [Real.add_one_le_exp (1:ℝ)])
  · apply (raw_backward _ _ _).mono
    rw [show 3*exp 1*t-(3*exp 1*t+r-1) = 1+-r by ring,exp_add,mul_assoc]

end
end KPZ.Comparison.Endpoint
