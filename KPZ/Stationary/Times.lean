module

public import KPZ.Stationary.Parabola

@[expose] public section

namespace KPZ.Stationary

open MeasureTheory ProbabilityTheory Filter Topology Real Set
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Comparison.Endpoint
open scoped NNReal ENNReal
noncomputable section

variable {σ ρ ν : LineLaw} {Q : FieldLaw} {τ : Time} {F : Passage} {f g : Line}
  {a b c d x y z v p q s t u ε δ C R : ℝ}

theorem large_time (hε : 0 < ε) (a b : ℝ) :
    ∃ τ : Time, b ≤ τ.val ∧ a*canonicalHeight τ ≤ ε*τ.val := by
  obtain ⟨t,ht⟩ := exists_gt (max (max 0 b) ((max 1 (a/ε))^3))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp ht
  obtain ⟨h₃,h₄⟩ := max_lt_iff.mp h₁
  let τ : Time := ⟨t,h₃⟩
  have h₅ : max 1 (a/ε) ≤ canonicalHeight τ := by
    apply (pow_le_pow_iff_left₀ (by positivity) (canonicalHeight_pos τ).le
      (by decide : 3 ≠ 0)).mp
    rw [canonicalHeight_cube]
    exact h₂.le
  obtain ⟨h₆,h₇⟩ := max_le_iff.mp h₅
  have h₈ := (div_le_iff₀' hε).mp (h₇.trans (le_self_pow₀ h₆ (by decide : 2 ≠ 0)))
  refine ⟨τ,h₄.le,?_⟩
  apply (mul_le_mul_of_nonneg_right h₈ (canonicalHeight_pos τ).le).trans_eq
  rw [mul_assoc,← pow_succ,canonicalHeight_cube]

theorem times (hq : QuadraticShape Q) (hε : 0 < ε) :
    ∃ T : ℕ → Time, Tendsto (fun n => (T n).val) atTop atTop ∧
      ∀ y : ℝ, ∀ᵐ F ∂(Q : Measure Passage), ∀ᶠ n in atTop, Parabola (T n) ε y F := by
  obtain ⟨C,p,hC,hp,h⟩ := hq ε hε
  let r (n : ℕ) := (n:ℝ)+1
  choose T ht hu using fun n : ℕ =>
    large_time hε (C*(r n+log 2)^p) (n:ℝ)
  refine ⟨T,tendsto_atTop_mono ht tendsto_natCast_atTop_atTop,fun y => ?_⟩
  let E (n : ℕ) := {F | ¬ Parabola (T n) ε y F}
  have hb (n : ℕ) : (Q : Measure Passage) (E n) ≤ ENNReal.ofReal (C*exp (-(n:ℝ))) := by
    have hn : 1 ≤ r n := by unfold r; simp
    have hc : (Q : Measure Passage).real (E n) ≤ C*exp (-(n:ℝ)) := by
      apply le_trans _ (show C*exp (-(r n)) ≤ C*exp (-(n:ℝ)) from
        mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg (le_add_of_nonneg_right
          zero_le_one))) (zero_le_one.trans hC))
      apply (h (T n) y (r n) hn).imp (Q := Parabola (T n) ε y)
      intro F hF v
      have hi := hF (y+(T n).val*v) y y (Or.inr rfl)
      have he : (y-(y+(T n).val*v))/(T n).val = -v := by
        have ht : 0 < (T n).val := (T n).property
        field_simp
        ring
      rw [squareCost_apply,he,neg_sq,sub_self,abs_zero,zero_div,add_zero] at hi
      exact hi.trans (add_le_add le_rfl (hu n))
    simpa only [Measure.real_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using
      ENNReal.ofReal_le_ofReal hc
  have hs := summable_exp_neg_nat.mul_left C
  have he : ∑' n, (Q : Measure Passage) (E n) ≠ ∞ :=
    ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (tsum_le_tsum hb)
  simpa only [E,mem_ofPred_eq,not_not] using ae_eventually_notMem he

end
end KPZ.Stationary
