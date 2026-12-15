module

public import KPZ.SharpMean.Scale

@[expose] public section

namespace KPZ.SharpMean

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Intervals Calibration Fields Comparison.Endpoint Comparison.Shape Comparison.Motion

variable {a b c d e u v r z ξ ξ' q p ε η δ A K M D H C R : ℝ} {t h n : ℝ≥0}
  {x y i j k o : ℤ} {ω : Slice} {ρ : Timeline} {S : Set ℝ}

def Anchor (t : ℝ≥0) (K : ℝ) (ω : Slice) :=
  ∀ i o : ℤ, i = 0 ∨ o = 0 → Estimate (1/2) (1/2) t K (K*beta t) i o ω

theorem anchors :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ t : ℝ≥0, 1 ≤ t → Except (clocks t) (1/20) (Anchor t K) := by
  have hq : Cone (1/2) := ⟨by norm_num,by norm_num⟩
  obtain ⟨C,p,hC,hp,h⟩ := RealMotion.uniform hq (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  obtain ⟨r,hr,he⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((tendsto_exp_neg_atTop_nhds_zero.const_mul C).eventually_le_const
      (by norm_num : C*0 < 1/20))).exists
  let R := r+log (2+1)+log 2
  have hR : 1 ≤ R := by
    unfold R
    linarith only [hr,log_nonneg (show (1:ℝ) ≤ 2+1 by norm_num),
      log_nonneg (show (1:ℝ) ≤ 2 by norm_num)]
  have hK := one_le_mul_of_one_le_of_one_le hC (one_le_rpow hR (zero_le_one.trans hp))
  refine ⟨C*R^p,hK,fun t ht => ?_⟩
  apply ((h t ht r hr).mono he).imp
  intro ω hw i o hio
  have ht' : 0 < (t:ℝ) := (zero_lt_one.trans_le ht : 0 < t)
  have hd : duration 0 t = t := by simp [duration]
  have hs : spanScale 0 t = t := by rw [spanScale,hd,max_eq_right ht]
  have h₁ := @hw 0 t (by simp) (by simp) (neg_nonpos.mpr t.coe_nonneg) ht' le_rfl i o R
  rw [hd,hs] at h₁
  have h₂ : Comparison.Shape.weight t t ↑(0:ℤ) r ≤ R := by
    simp only [Comparison.Shape.weight,Int.cast_zero,abs_zero,zero_div,add_zero,
      div_self ht'.ne',R,le_refl]
  have h₃ := h₁ (by rcases hio with rfl|rfl; exact .inl h₂; exact .inr h₂)
  exact h₃.mono (mul_le_mul_of_nonneg_left
    (by simpa using rpow_le_rpow_of_exponent_le hR hp) (zero_le_one.trans hC)) le_rfl

theorem Anchor.first (h : Anchor t K ω) (hg : passageScore 0 x ω ≠ ⊥) :
    (1/2)*bill (1/2) t x ≤ Q0 t 0 x ω + K*beta t := by
  simpa only [Int.cast_zero,sub_zero,show (1:ℝ)-1/2=1/2 by norm_num] using
    (h 0 x (.inl rfl)).lower hg

theorem Anchor.last (h : Anchor t K (relabel (Equiv.addRight x) ω))
    (hg : passageScore y x ω ≠ ⊥) :
    (1/2)*bill (1/2) t ((x:ℝ)-y) ≤ Q0 t y x ω + K*beta t := by
  have h₁ := (h (y-x) 0 (.inr rfl)).lower (by simpa [score_shift] using hg)
  rw [show (1:ℝ)-1/2=1/2 by norm_num] at h₁
  simpa [Q0_shift] using h₁

end
end KPZ.SharpMean
