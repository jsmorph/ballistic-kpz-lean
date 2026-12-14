module

public import KPZ.Fields.Iterate
public import KPZ.Fields.MeanBounds

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Real

/-- A relative lower comparison of the mean with twice the mean on the half interval.
Moving the doubled endpoint by two rounded widths compensates for rounding the split site. -/
def MeanStep : Prop :=
  ∃ C P ρ : ℝ, 0 < C ∧ 0 < P ∧ 0 < ρ ∧ ρ ≤ 1/4 ∧
    ∀ᶠ t : ℝ≥0 in atTop, ∀ x : ℤ, 0 ≤ x → (x : ℝ) ≤ ρ*t →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1/16 →
        (1-ε)*B t x ≤ B (t+t) (outward t x)/2 + C*beta t/ε^P

variable {t : ℝ≥0} {x : ℤ} {ρ : ℝ}

private theorem scaled_step {s : ℝ≥0} {a b C e d : ℝ} (hs : 0 < s)
    (he : 0 < e) (hC : 0 < C) (hd : beta s / (s : ℝ) ≤ d)
    (h : a ≤ b/2 + C*beta s/e) :
    a / s ≤ b / ((s+s : ℝ≥0) : ℝ) + C*d/e := by
  apply (div_le_div_of_nonneg_right h s.coe_nonneg).trans
  have hp := NNReal.coe_pos.mpr hs
  rw [NNReal.coe_add,add_div]
  apply add_le_add
  · exact le_of_eq (by field_simp; ring)
  · apply le_trans _ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd hC.le) he.le)
    exact le_of_eq (by ring)

private theorem dyadic_shape (ht : 0 < t)
    (hx : ∀ n, |(shifted t x n : ℝ)/dyadic t n| ≤ 1/2)
    {A L : ℝ} (h : ∀ n, A ≤ B (dyadic t n) (shifted t x n) / (dyadic t n : ℝ))
    (hl : ∀ n, loss ((shifted t x n : ℝ)/dyadic t n) ≤ L) : A ≤ L := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨n,hn⟩ := ((dyadic_tendsto ht).eventually
    (mean_shape_upper (by norm_num : (1/2 : ℝ) < 1) hε)).exists
  have hp := NNReal.coe_pos.mpr (ht.trans_le (le_dyadic t n))
  have hv := hx n
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp] at hv
  apply (h n).trans
  rw [div_le_iff₀ hp]
  apply (hn _ hv).trans
  rw [shapeCost,Int.cast_zero,sub_zero]
  linarith only [mul_le_mul_of_nonneg_left (hl n) hp.le]

theorem MeanStep.local_upper (h : MeanStep) (hg : BetaGrowth) (ha : AngularContraction)
    (hw : WindowTail) :
    ∃ K ρ : ℝ, 0 < K ∧ 0 < ρ ∧ ρ ≤ 1/4 ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ x : ℤ,
      |(x : ℝ)/t| ≤ ρ → B t x ≤ (17/16)*shapeCost t 0 x + K*beta t := by
  obtain ⟨C,P,b,hC,hP,hb,hb',hs⟩ := h
  obtain ⟨r,hr,hr',hh⟩ := ha.geometric
  obtain ⟨R,hR,hd⟩ := drift_control hg ha
  obtain ⟨D,hD,hi⟩ := relative_iteration hr hr' hP
  obtain ⟨L,hL,hl⟩ := hw.loss_change hR (by norm_num : (0 : ℝ) < 1/64)
  let K := 2 * (L + D*(2*C))
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K,b/2,hK,half_pos hb,by linarith,?_⟩
  filter_upwards [along_dyadics hs,hh,hd,hl,eventually_gt_atTop 0,hw.angle_small R (half_pos hb)]
    with t hs hh hd hl ht he z hz
  have hp := NNReal.coe_pos.mpr ht
  let x := |z|
  have hx : 0 ≤ x := abs_nonneg _
  have hx₀ : |(x : ℝ)/t| ≤ b/2 := by
    rw [abs_div] at hz ⊢
    simpa [x] using hz
  have hv (n : ℕ) : |(shifted t x n : ℝ)/dyadic t n| ≤ b := by
    have hd' := hd x n
    linarith only [hd',he,hx₀,abs_sub_abs_le_abs_sub
      ((shifted t x n : ℝ)/dyadic t n) ((x : ℝ)/t)]
  let a := fun n => B (dyadic t n) (shifted t x n) / (dyadic t n : ℝ)
  let U := 2*C * (beta t / (t : ℝ))
  have hU : 0 ≤ U := mul_nonneg (by positivity) (beta_div_pos ht).le
  have ha₀ : 0 ≤ a 0 := div_nonneg (B_nonneg _ _) (NNReal.coe_nonneg _)
  have h₁ (n : ℕ) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1/16) :
      (1-ε)*a n ≤ a (n+1) + U*r^n/ε^P := by
    have ht' := ht.trans_le (le_dyadic t n)
    have hvel := hv n
    rw [abs_div,abs_of_pos (NNReal.coe_pos.mpr ht'),div_le_iff₀ (NNReal.coe_pos.mpr ht')] at hvel
    have hf := hs n _ (shifted_nonneg t hx n) ((le_abs_self _).trans hvel) _ hε hε'
    have hf' := scaled_step ht' (rpow_pos_of_pos hε P) hC (hh n).2 hf
    unfold a U
    rw [← mul_div_assoc,dyadic_succ,shifted]
    exact hf'.trans_eq (by ring)
  have h₂ := hi a U ha₀ hU h₁
  have h₃ := dyadic_shape ht
    (fun n => (hv n).trans (by linarith : b ≤ 1/2))
    (fun n => sub_le_iff_le_add.mpr (h₂ n))
    (fun n => hl _ _ (hx₀.trans (by linarith)) (hd x n))
  simp only [a,dyadic_zero,shifted,U] at h₃
  have h₄ := mul_le_mul_of_nonneg_right h₃ hp.le
  simp only [sub_mul,add_mul,mul_assoc,div_mul_cancel₀ _ hp.ne'] at h₄
  have hz' : shapeCost t 0 z = t * loss ((x : ℝ)/t) := by
    rw [shapeCost,Int.cast_zero,sub_zero,show (x : ℝ) = |(z : ℝ)| by simp [x],
      ← loss_abs ((z : ℝ)/t),abs_div,abs_of_pos hp]
  rw [← B_abs t z,hz']
  change B t x ≤ _
  have hn := loss_nonneg (hx₀.trans (by linarith : b/2 ≤ 1))
  unfold K
  linarith only [h₄,mul_nonneg hp.le hn,mul_pos hL (beta_pos t),
    mul_pos (mul_pos hD hC) (beta_pos t)]

theorem WindowTail.small_direction (hw : WindowTail) (hρ : 0 < ρ) (hρ' : ρ ≤ 1) :
    ∀ᶠ t : ℝ≥0 in atTop, ∀ x : ℤ, |(x : ℝ)/t| ≤ 1 →
      shapeCost t 0 x < (t : ℝ)^(3/4 : ℝ) → |(x : ℝ)/t| ≤ ρ := by
  have hp := hw.loss_pos hρ hρ'
  have h := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/4)).comp
    (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  filter_upwards [h.eventually_ge_atTop (1/loss ρ),eventually_gt_atTop 0] with t ht ht' x hx hs
  have hp' := NNReal.coe_pos.mpr ht'
  have he : 1 ≤ (t : ℝ)^(1/4 : ℝ)*loss ρ := (div_le_iff₀ hp).mp ht
  have hh := mul_le_mul_of_nonneg_left he (rpow_pos_of_pos hp' (3/4)).le
  rw [mul_one,← mul_assoc,← rpow_add hp',show (3/4 : ℝ)+1/4=1 by norm_num,rpow_one] at hh
  by_contra! h'
  have hl := loss_mono ⟨hρ.le,hρ'⟩ ⟨abs_nonneg _,hx⟩ h'.le
  rw [loss_abs] at hl
  rw [shapeCost,Int.cast_zero,sub_zero] at hs
  exact hs.not_ge (hh.trans (mul_le_mul_of_nonneg_left hl hp'.le))

theorem MeanStep.relative (h : MeanStep) (hg : BetaGrowth) (ha : AngularContraction)
    (hw : WindowTail) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ x : ℤ,
      |((x : ℝ)-↑(0 : ℤ))/t| ≤ 1/2 → shapeCost t 0 x < (t : ℝ)^(3/4 : ℝ) →
      |B t x - shapeCost t 0 x| ≤ shapeCost t 0 x / 16 + K*beta t := by
  obtain ⟨D,ρ,hD,hρ,hρ',hh⟩ := h.local_upper hg ha hw
  have hq : (1/2 : ℝ) < 1 := by norm_num
  refine ⟨D+1,by positivity,?_⟩
  filter_upwards [hh,hw.small_direction hρ (by linarith),mean_lower hq,eventually_gt_atTop 0]
    with t h hs hl ht x hx hx'
  rw [Int.cast_zero,sub_zero] at hx
  have hu := h x (hs x (by linarith) hx')
  have hp := NNReal.coe_pos.mpr ht
  have hn := mul_nonneg hp.le (loss_nonneg (hx.trans hq.le))
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp] at hx
  have he := hl x hx
  have he' : exp (-(reachRate (1/2)/2)*(t : ℝ)) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (half_pos (reachRate_pos hq)).le) hp.le)
  rw [shapeCost,Int.cast_zero,sub_zero] at hu ⊢
  rw [abs_le]
  constructor <;> linarith only [hu,he,he',hn,beta_one_le t,mul_pos hD (beta_pos t)]

end
end KPZ.Fields
