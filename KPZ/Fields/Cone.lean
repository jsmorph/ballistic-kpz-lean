module

public import KPZ.Fields.ShapePower
public import KPZ.Fields.Point

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real

variable {t : ℝ≥0} {R q θ δ ε u : ℝ} {x y : ℤ} {ω : Slice}

def shapeCost (t : ℝ≥0) (x y : ℤ) := (t : ℝ)*loss (((y : ℝ)-x)/t)

def AccuratePair (t : ℝ≥0) (x y : ℤ) (e : ℝ) (ω : Slice) : Prop :=
  ∃ k : ℕ, passageScore x y ω = ↑k ∧ |speed*t - (k : ℝ) - shapeCost t x y| ≤ e

theorem AccuratePair.mono {a b : ℝ} (h : AccuratePair t x y a ω) (hab : a ≤ b) :
    AccuratePair t x y b ω := by
  obtain ⟨k,hk,he⟩ := h
  exact ⟨k,hk,he.trans hab⟩

theorem AccuratePair.iff {e : ℝ} :
    AccuratePair t x y e ω ↔ passageScore x y ω ≠ ⊥ ∧ |Q0 t x y ω - shapeCost t x y| ≤ e := by
  constructor
  · rintro ⟨k,hk,he⟩
    exact ⟨by simp [hk],by rwa [Q0,score0_eq hk]⟩
  · rintro ⟨h,he⟩
    obtain ⟨k,hk⟩ := WithBot.ne_bot_iff_exists.mp h
    exact ⟨k,hk.symm,by rwa [Q0,score0_eq hk.symm] at he⟩

theorem accuratePair_measurable (t : ℝ≥0) (x y : ℤ) (e : ℝ) :
    MeasurableSet {ω | AccuratePair t x y e ω} := by
  simp only [AccuratePair,Set.ofPred_exists]
  exact MeasurableSet.iUnion fun _ => (passageScore_measurable _ _ _).inter (MeasurableSet.const _)

def ConeAccurate (t : ℝ≥0) (R q e : ℝ) (ω : Slice) : Prop :=
  ∀ x y : ℤ, |(x : ℝ)| ≤ R*t → |((y : ℝ)-x)/t| ≤ q → AccuratePair t x y e ω

theorem coneAccurate_measurable (t : ℝ≥0) (R q e : ℝ) :
    MeasurableSet {ω | ConeAccurate t R q e ω} := by
  simp only [ConeAccurate,Set.ofPred_forall]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => accuratePair_measurable _ _ _ _

private theorem cone_bound (hR : 0 ≤ R) (hq : q < 1) (hu : 1 ≤ u)
    (ht : 2 ≤ (t : ℝ)) (hl : 1 ≤ log t)
    (h₁ : timeFactor (u+1) * shapeError t ≤ t)
    (h₂ : scoreFactor q (u+1) * shapeError t ≤ (1-q)*t) {e : ℝ}
    (he : (scoreFactor q (u+1)+2) * shapeError t ≤ e) :
    (clocks t).real {ω | ¬ConeAccurate t R q e ω} ≤ 6*(2*R+1) * exp (-(u^2)) := by
  have hp : 0 < (t : ℝ) := by linarith
  let X := window 0 ⌊R*t⌋₊
  let D := (window 0 ⌊(t : ℝ)⌋₊).filter fun d : ℤ => |(d : ℝ)| ≤ q*t
  let F (p : ℤ × ℤ) := (relabel (Equiv.addRight p.1)) ⁻¹'
    {ω | ¬Accurate p.2 t (scoreFactor q (u+1)+2) ω}
  have hF (p) (h : p ∈ X ×ˢ D) : (clocks t).real (F p) ≤ 2*(t : ℝ)^(-(u^2+1+1)) := by
    unfold F
    apply le_trans ((relabel_clocks (Equiv.addRight p.1) t).measureReal_preimage
      (measurable_accurate p.2 t (scoreFactor q (u+1)+2)).compl.nullMeasurableSet).le
    exact interior_deviation hq (by linarith) (by positivity) (by nlinarith) ht h₁ h₂
      (Finset.mem_filter.mp (Finset.mem_product.mp h).2).2
  have hs : {ω | ¬ConeAccurate t R q e ω} ⊆ ⋃ p ∈ X ×ˢ D, F p := by
    intro ω hw
    by_contra h
    apply hw
    intro x y hx hy
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,← Int.cast_sub] at hy
    have hX : x ∈ X := by
      rw [mem_window,sub_zero]
      exact Nat.le_floor (by rwa [cast_abs_int])
    have hD : y-x ∈ D := by
      refine Finset.mem_filter.mpr ⟨?_,hy⟩
      rw [mem_window,sub_zero]
      exact Nat.le_floor (by rw [cast_abs_int]; exact hy.trans (mul_lt_of_lt_one_left hp hq).le)
    have hg : Accurate (y-x) t (scoreFactor q (u+1)+2) (relabel (Equiv.addRight x) ω) :=
      by_contra fun hn => h (Set.mem_iUnion.mpr ⟨(x,y-x),Set.mem_iUnion.mpr
        ⟨Finset.mem_product.mpr ⟨hX,hD⟩,hn⟩⟩)
    obtain ⟨k,hk,hk'⟩ := hg
    rw [score_shift,zero_add,sub_add_cancel] at hk
    refine ⟨k,hk,?_⟩
    rw [shapeCost,loss,show speed*(t : ℝ) - k - t*(speed-profile (((y : ℝ)-x)/t)) =
      -((k : ℝ) - scoreShape (y-x : ℤ) t) by rw [scoreShape,Int.cast_sub]; ring,abs_neg]
    exact hk'.trans he
  have hX : (X.card : ℝ) ≤ (2*R+1)*t := by
    rw [window_card]
    push_cast
    linarith [Nat.floor_le (show 0 ≤ R*t by positivity)]
  have hD : (D.card : ℝ) ≤ 3*t := by
    have hm : D.card ≤ (window 0 ⌊(t : ℝ)⌋₊).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    rw [window_card] at hm
    apply le_trans (Nat.cast_le.mpr hm)
    push_cast
    linarith [Nat.floor_le hp.le]
  apply (measureReal_mono hs (measure_ne_top _ _)).trans
  apply (measureReal_biUnion_finset_le _ _).trans
  calc
    _ ≤ ∑ _ ∈ X ×ˢ D, 2*(t : ℝ)^(-(u^2+1+1)) := Finset.sum_le_sum hF
    _ ≤ (2*R+1)*t * (3*t) * (2*(t : ℝ)^(-(u^2+1+1))) := by
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_product,Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hX hD (by positivity) (by positivity))
        (by positivity)
    _ = 6*(2*R+1) * (t : ℝ)^(-(u^2)) := by
      rw [show -(u^2+1+1) = -(u^2)-1-1 by ring,rpow_sub hp,rpow_sub hp,rpow_one]
      field_simp
      ring
    _ ≤ _ := by
      rw [rpow_def_of_pos hp]
      apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) (by positivity)
      nlinarith [mul_le_mul_of_nonneg_right hl (sq_nonneg u)]

theorem cone_gaussian (hR : 0 ≤ R) (hq : q < 1) (hθ : 1/2 < θ)
    (hδ : δ+1/2 < 1) :
    ∀ᶠ t : ℝ≥0 in atTop, ∀ u : ℝ, 1 ≤ u → u ≤ (t : ℝ)^δ →
      (clocks t).real {ω | ¬ConeAccurate t R q (u*(t : ℝ)^θ) ω} ≤
        6*(2*R+1) * exp (-(u^2)) := by
  let C := scoreFactor q 2 + 38
  have hC : 0 < C := by unfold C; linarith [scoreFactor_pos hq (show (0 : ℝ) < 2 by norm_num)]
  have h := NNReal.tendsto_coe_atTop.mpr tendsto_id
  filter_upwards [interior_margins hq zero_lt_one hδ le_rfl,h.eventually_ge_atTop 2,
    (tendsto_log_atTop.comp h).eventually_ge_atTop 1,
    h.eventually (shape_error_power hθ (inv_pos.mpr hC))] with t hm ht hl he u hu hu'
  obtain ⟨h₁,h₂,_⟩ := hm u hu hu'
  apply cone_bound hR hq hu ht hl h₁ h₂
  have h₀ : 0 ≤ shapeError t := sqrt_nonneg _
  refine (mul_le_mul (factor_bound hq hu).2 he h₀ (mul_nonneg hC.le (zero_le_one.trans hu))).trans ?_
  change C * u * (C⁻¹ * (t:ℝ)^θ) ≤ _
  rw [mul_mul_mul_comm,mul_inv_cancel₀ hC.ne',one_mul]

theorem cone_square_accuracy (hR : 0 ≤ R) (hq : q < 1) (hε : 0 < ε)
    (hθ : δ+1/2 < θ) (hθ' : θ ≤ 1) :
    ∀ᶠ t : ℝ≥0 in atTop, ∀ u : ℝ, 1 ≤ u → u ≤ (t : ℝ)^δ →
      (clocks t).real {ω | ¬ConeAccurate t R q (ε*(t : ℝ)^θ) ω} ≤
        6*(2*R+1) * exp (-(u^2)) := by
  have h := NNReal.tendsto_coe_atTop.mpr tendsto_id
  filter_upwards [interior_margins hq hε hθ hθ',h.eventually_ge_atTop 2,
    (tendsto_log_atTop.comp h).eventually_ge_atTop 1] with t hm ht hl u hu hu'
  obtain ⟨h₁,h₂,he⟩ := hm u hu hu'
  exact cone_bound hR hq hu ht hl h₁ h₂ he

theorem cone_accuracy (hR : 0 ≤ R) (hq : q < 1) (hε : 0 < ε)
    (hθ : δ+1/2 < θ) (hθ' : θ ≤ 1) :
    ∀ᶠ t : ℝ≥0 in atTop, ∀ u : ℝ, 1 ≤ u → u ≤ (t : ℝ)^δ →
      (clocks t).real {ω | ¬ConeAccurate t R q (ε*(t : ℝ)^θ) ω} ≤
        6*(2*R+1) * exp (-u) := by
  filter_upwards [cone_square_accuracy hR hq hε hθ hθ'] with t h u hu hu'
  exact (h u hu hu').trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) (by positivity))

end
end KPZ.Fields
