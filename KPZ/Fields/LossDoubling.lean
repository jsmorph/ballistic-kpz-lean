module

public import KPZ.Fields.Window

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration

variable {z : ℝ}

theorem WindowTail.loss_two (hw : WindowTail) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ z : ℝ,
      0 < z → z ≤ 0.99 → z ≤ 2 * angularWidth t → loss z ≤ A * (beta t / (t : ℝ)) := by
  obtain ⟨D,hD,h⟩ := hw.mean
  refine ⟨D+1,by positivity,?_⟩
  have hq : (0.995 : ℝ) < 1 := by norm_num
  filter_upwards [h,mean_lower hq,(NNReal.tendsto_coe_atTop.mpr tendsto_id).eventually_ge_atTop
    200] with t hB hL ht z hz hq' hw'
  change 200 ≤ (t : ℝ) at ht
  have hp : 0 < (t : ℝ) := by linarith
  let n := ⌈z*(t : ℝ)⌉₊
  have hn : n ≤ 2 * cellSize t := by
    apply Nat.ceil_le.mpr
    push_cast
    have he := mul_le_mul_of_nonneg_right hw' hp.le
    rw [mul_assoc,mul_comm (angularWidth t),← spatialWidth] at he
    exact he.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num))
  have hn' : (n : ℤ) ∈ Finset.Icc (0 : ℤ) (2 * cellSize t) := by
    rw [Finset.mem_Icc]
    exact ⟨by omega,by exact_mod_cast hn⟩
  have h₁ : z ≤ (n : ℝ)/t := (le_div_iff₀ hp).mpr (Nat.le_ceil _)
  have h₂ : (n : ℝ) ≤ 0.995*t := by
    have hlt : (n : ℝ) < z*t+1 := Nat.ceil_lt_add_one (mul_pos hz hp).le
    linarith [mul_le_mul_of_nonneg_right hq' hp.le]
  have h₃ := loss_mono (show z ∈ Set.Icc 0 1 from ⟨hz.le,by linarith⟩)
    (show (n : ℝ)/t ∈ Set.Icc 0 1 from ⟨by positivity,(div_le_one hp).mpr (by linarith)⟩) h₁
  have h₄ := hL n (by rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)]; exact h₂)
  rw [Int.cast_natCast] at h₄
  have he : exp (-(reachRate 0.995/2)*(t : ℝ)) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (half_pos (reachRate_pos hq)).le) hp.le)
  rw [← mul_div_assoc,le_div_iff₀ hp]
  linarith only [hB _ hn',he,h₄,mul_le_mul_of_nonneg_left h₃ hp.le,beta_one_le t]

private theorem half_loss_pos (hw : WindowTail) (hz : 0 < z) (hq : z ≤ 0.99)
    (h : 0 < loss z) : 0 < loss (z/2) := by
  obtain ⟨A,_,hA⟩ := hw.loss_two
  have h₀ := beta_div_tendsto.const_mul A
  rw [mul_zero] at h₀
  obtain ⟨t,ht,he,hβ⟩ := (hA.and ((h₀.eventually (gt_mem_nhds h)).and
    (eventually_gt_atTop 0))).exists
  by_contra! hl
  have hw' : z/2 ≤ angularWidth t := le_width (by constructor <;> linarith)
    (hl.trans (beta_div_pos hβ).le)
  exact he.not_ge (ht z hz hq (by linarith))

theorem WindowTail.loss_pos (hw : WindowTail) (hz : 0 < z) (hz' : z ≤ 1) :
    0 < loss z := by
  have hb (n : ℕ) : (0.99 : ℝ)*(1/2 : ℝ)^n ≤ 0.99 :=
    mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
  have h (n : ℕ) : 0 < loss (0.99*(1/2 : ℝ)^n) := by
    induction n with
    | zero =>
      rw [pow_zero,mul_one]
      have he := profile_edge (a := 0.99) (by norm_num)
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 0.99)] at he
      unfold loss
      linarith [tiltSpeed_one,rate_log_lt,speed_lower_ten]
    | succ n ih =>
      rw [pow_succ,← mul_assoc,mul_one_div]
      exact half_loss_pos hw (by positivity) (hb n) ih
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hz (show (1/2 : ℝ) < 1 by norm_num)
  exact (h n).trans_le (loss_mono ⟨by positivity,by linarith [hb n]⟩ ⟨hz.le,hz'⟩
    ((mul_le_of_le_one_left (by positivity) (by norm_num)).trans hn.le))

theorem WindowTail.angular_tendsto (hw : WindowTail) :
    Tendsto angularWidth atTop (𝓝[>] 0) :=
  (width_tendsto fun _ hx hu => hw.loss_pos hx hu).comp beta_div_tendsto_pos

theorem WindowTail.doubling (hw : WindowTail) :
    ∃ A : ℝ, 0 < A ∧ ∀ z : ℝ, 0 < z → z ≤ 1/2 → loss (2*z) ≤ A * loss z := by
  obtain ⟨A,hA,h⟩ := hw.loss_two
  have h₀ := hw.loss_pos zero_lt_one le_rfl
  have hθ := (tendsto_nhdsWithin_iff.mp hw.angular_tendsto).1
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    (h.and ((beta_div_tendsto.eventually (gt_mem_nhds h₀)).and
      ((hθ.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 0.49))).and
        (eventually_gt_atTop 0))))
  have ht := (hT T le_rfl).2.2.2
  have hd := hw.loss_pos (angularWidth_pos ht) (angularWidth_le_one ht)
  refine ⟨max A (speed / loss (angularWidth T)),lt_max_of_lt_left hA,?_⟩
  intro z hz hz'
  have hm := (hw.loss_pos hz (by linarith)).le
  rcases le_total z (angularWidth T) with hu|hu
  · obtain ⟨S,hS,hS'⟩ := ((eventually_ge_atTop T).and
      (hθ.eventually (gt_mem_nhds hz))).exists
    have hc : ContinuousOn angularWidth (Set.Icc T S) :=
      fun _ hh => (angularWidth_continuous (ht.trans_le hh.1)).continuousWithinAt
    obtain ⟨t,ht',he⟩ := intermediate_value_Icc' hS hc
      (show z ∈ Set.Icc (angularWidth S) (angularWidth T) from ⟨hS'.le,hu⟩)
    obtain ⟨hl,hβ,hq,ht₀⟩ := hT t ht'.1
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) hm)
    rw [← he]
    have hE : loss (angularWidth t) = beta t / (t : ℝ) :=
      loss_width (beta_div_pos ht₀).le hβ.le
    rw [hE]
    exact hl _ (by have := angularWidth_pos ht₀; positivity) (by linarith) le_rfl
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) hm)
    have hl : loss (angularWidth T) ≤ loss z := loss_mono (width_mem (beta_div_pos ht).le) ⟨hz.le,by linarith⟩ hu
    have he := mul_le_mul_of_nonneg_left hl (div_pos speed_pos hd).le
    rw [div_mul_cancel₀ _ hd.ne'] at he
    exact (loss_upper (by rw [abs_of_pos (by positivity)]; linarith)).trans he

end
end KPZ.Fields
