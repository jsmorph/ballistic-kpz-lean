module

public import KPZ.Horizon.Scaled

@[expose] public section

namespace KPZ.Horizon

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability Reference
open Profiles hiding position
open KPZDirectedLandscape Intrinsic Drift Set

variable {w : Seeds} {n : ℕ} {a b ε B : ℝ}

def Envelope (a b : ℝ) (w : Seeds) (ε B : ℝ) (n : ℕ) : Prop :=
  ∀ i, advantage a b w n i ≤ B + ((b-a)*position n i + ε*|position n i|)

private theorem prev_bound (a ε : ℝ) (hε : 0 < ε) (n : ℕ) (hn : 0 < n) (i : ℤ) :
    a * position n i - ε * |position n i| - (|a| + ε) ≤
    a * position n (i-1) - ε * |position n (i-1)| := by
  have h₀ : 1/(n:ℝ)^2 ≤ 1 := one_div_le_one_div_of_le (by norm_num) (one_le_pow₀
    (show (1:ℝ) ≤ n by exact_mod_cast hn)) |>.trans_eq one_div_one
  let δ := 1 / (n:ℝ)^2
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hu : a*δ ≤ |a| :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) hδ).trans
      (mul_le_of_le_one_right (abs_nonneg _) h₀)
  have hv : |position n i - δ| ≤ |position n i| + 1 := by
    refine (abs_sub _ _).trans (add_le_add_right ?_ _)
    rwa [abs_of_nonneg hδ]
  rw [position_prev]
  linarith only [hu,mul_le_mul_of_nonneg_left hv hε.le]

theorem envelopes (h₁ : Good w.1) (h₂ : Good w.2) (a b : ℝ) (hε : 0 < ε) :
    ∃ B, ∀ᶠ n in atTop, Envelope a b w ε B n := by
  obtain ⟨C,_,hc⟩ := h₁.clock.input_bound h₁.small a (half_pos hε)
  obtain ⟨D,_,hd⟩ := h₂.clock.input_bound h₂.small b (half_pos hε)
  refine ⟨C+D+(|a|+ε/2),?_⟩
  filter_upwards [hc,hd,eventually_gt_atTop 0] with n hn hm hn' i
  have h := (abs_le.mp (hm i)).2
  unfold advantage
  rcases min_choice (scaledInput a n w.1 (i-1)) (scaledInput a n w.1 i) with he|he
  · rw [he]
    linarith only [h,(abs_le.mp (hn (i-1))).1,prev_bound a _ (half_pos hε) n hn' i]
  rw [he]
  linarith only [h,(abs_le.mp (hn i)).1,abs_nonneg a,hε]

theorem Envelope.bound (h : Envelope a b w ε B n)
    (hε : 0 ≤ ε) (hε' : ε ≤ b-a) (i : ℤ) :
    bounded (advantage a b w n) i ∧
    ∀ j ≤ i, advantage a b w n j ≤ B + ((b-a)*position n i + ε*|position n i|) := by
  have hu : ∀ j ≤ i, advantage a b w n j ≤ B + ((b-a)*position n i + ε*|position n i|) :=
    fun j hj => (h j).trans (add_le_add_right (cone_mono hε hε' (position_mono n hj)) _)
  exact ⟨⟨_,hu⟩,hu⟩

theorem level_bound (hab : a < b) (h₁ : Good w.1) (h₂ : Good w.2) :
    ∃ B, ∀ᶠ n in atTop, ∀ i, level a b w n i ≤ B + b * position n i + (1/4)*|position n i| := by
  let δ := min (b-a) (1/8)
  have hδ : 0 < δ := lt_min (sub_pos.mpr hab) (by norm_num)
  obtain ⟨C,hc⟩ := envelopes h₁ h₂ a b hδ
  obtain ⟨D,_,hd⟩ := h₁.clock.input_bound h₁.small a (by norm_num : (0:ℝ) < 1/8)
  refine ⟨C+D,?_⟩
  filter_upwards [hc,hd,eventually_gt_atTop 0] with n h h' hn i
  obtain ⟨hb,hu⟩ := h.bound hδ.le (min_le_left _ _) i
  have ht := (bonus_le_iff hn hb).mpr hu
  unfold bonus at ht
  linarith only [ht,(abs_le.mp (h' i)).2,mul_le_mul_of_nonneg_right
    (show δ ≤ 1/8 from min_le_right _ _) (abs_nonneg (position n i))]

theorem level_dominated (hab : a < b) (h₁ : Good w.1) (h₂ : Good w.2) :
    ∃ B, ∀ᶠ n in atTop, ∀ i, level a b w n i + |position n i|/2 ≤ B +
      max (scaledInput (b+1) n w.1 i) (scaledInput (b-1) n w.1 i) := by
  obtain ⟨B,hb⟩ := level_bound hab h₁ h₂
  obtain ⟨C,hC,hc⟩ := h₁.clock.input_bound h₁.small (b+1) (by norm_num : (0:ℝ) < 1/4)
  obtain ⟨D,hD,hd⟩ := h₁.clock.input_bound h₁.small (b-1) (by norm_num : (0:ℝ) < 1/4)
  refine ⟨B+C+D,?_⟩
  filter_upwards [hb,hc,hd] with n h hc hd i
  have hu := h i
  rcases le_total 0 (position n i) with hi|hi
  · have hl := (abs_le.mp (hc i)).1
    rw [abs_of_nonneg hi] at hu hl ⊢
    apply le_trans _ (add_le_add_right (le_max_left _ _) _)
    linarith only [hl,hu,hD]
  have hl := (abs_le.mp (hd i)).1
  rw [abs_of_nonpos hi] at hu hl ⊢
  apply le_trans _ (add_le_add_right (le_max_right _ _) _)
  linarith only [hl,hu,hC]

end
end KPZ.Horizon
