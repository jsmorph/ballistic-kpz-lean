module

public import KPZ.Fields.Tiles

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration

def maxSpeed := 3 * exp 1 + 1

theorem maxSpeed_pos : 0 < maxSpeed := by unfold maxSpeed; positivity

def Restricted (t : ℝ≥0) (ω : Slice) : Prop :=
  ∀ z : ℤ, passageScore 0 z ω ≠ ⊥ → |(z : ℝ)| ≤ maxSpeed*t

theorem restricted_measurable (t : ℝ≥0) : MeasurableSet {ω | Restricted t ω} := by
  simp only [Restricted,ne_eq,not_imp_comm (a := _ = ⊥)]
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    measurable_unreachable _ _

theorem restricted_estimate (t : ℝ≥0) :
    (clocks t).real {ω | ¬Restricted t ω} ≤ exp (-t) := by
  let n := ⌈maxSpeed*t⌉₊
  apply le_trans _ ((ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((word_bound t 0 n).trans (min_le_right _ _))).trans ?_)
  · apply measureReal_mono _ (measure_ne_top _ _)
    intro ω hn
    by_contra he
    apply hn
    intro z hz
    obtain ⟨k,hk⟩ := WithBot.ne_bot_iff_exists.mp hz
    obtain ⟨A,w,hp,ha,_⟩ := score_has_path hk.symm
    have hl : w.length < n := lt_of_not_ge fun hh => he ⟨A,w,hp,hh⟩
    apply le_trans _ (Nat.lt_ceil.mp hl).le
    rw [← ha,← cast_abs_int]
    have hd := decision_bound 0 w
    rw [sub_zero] at hd
    exact Nat.cast_le.mpr (by omega)
  · rw [ENNReal.toReal_ofReal (exp_pos _).le,exp_le_exp]
    have h : maxSpeed*t ≤ n := Nat.le_ceil _
    unfold maxSpeed at h
    linarith

def FarLower (t : ℝ≥0) (c : ℝ) (ω : Slice) : Prop :=
  ∀ x y : ℤ, |(x : ℝ)| ≤ maxSpeed*t →
    -c*t ≤ Q0 t x y ω ∧ (t/4 < |(y : ℝ)-x| → 4*c*t ≤ Q0 t x y ω)

theorem far_lower_measurable (t : ℝ≥0) (c : ℝ) :
    MeasurableSet {ω | FarLower t c ω} := by
  simp only [FarLower,Set.ofPred_forall,Set.ofPred_and]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ =>
      (measurableSet_le measurable_const (measurable_Q0 _ _ _)).inter
        (MeasurableSet.iInter fun _ => measurableSet_le measurable_const (measurable_Q0 _ _ _))

private theorem far_panel {t : ℝ≥0} {ω : Slice} {c : ℝ} (ht : 0 < t)
    (hc : 0 < c) (hc' : 4*c ≤ 0.001) (hc'' : 8*c ≤ loss (1/4)) (he : (t : ℝ)^(3/4:ℝ) ≤ c*t)
    (hg : ConeAccurate t maxSpeed 0.99 ((t : ℝ)^(3/4 : ℝ)) ω)
    (hf : ω ∉ farFailure t maxSpeed 0.99 0.001) : FarLower t c ω := by
  intro x y hx
  have hp := NNReal.coe_pos.mpr ht
  let z := ((y : ℝ)-x)/(t : ℝ)
  rcases le_or_gt |z| 0.99 with hz|hz
  · have h₁ := (abs_le.mp (AccuratePair.iff.mp (hg x y hx hz)).2).1
    have hn := shapeCost_nonneg (hz.trans (by norm_num))
    refine ⟨by linarith only [h₁,hn,he],?_⟩
    intro hs
    have hh : 1/4 ≤ |z| := by
      unfold z
      rw [abs_div,abs_of_pos hp,le_div_iff₀ hp]
      linarith
    have hl := hc''.trans (loss_mono (by norm_num : (1/4 : ℝ) ∈ Set.Icc 0 1)
      ⟨abs_nonneg _,hz.trans (by norm_num)⟩ hh)
    rw [loss_abs] at hl
    change -((t : ℝ)^(3/4:ℝ)) ≤ Q0 t x y ω - t*loss z at h₁
    linarith only [h₁,he,mul_le_mul_of_nonneg_left hl hp.le,mul_pos hc hp]
  · have hl : 0.001*t ≤ Q0 t x y ω := by
      cases h : passageScore x y ω using WithBot.recBotCoe with
      | bot =>
        simp only [Q0,score0,h,WithBot.unbotD_bot,Nat.cast_zero,sub_zero]
        exact mul_le_mul_of_nonneg_right (by linarith [speed_lower_ten]) hp.le
      | coe k =>
        rw [Q0,score0_eq h]
        exact le_of_not_gt fun h' => hf ⟨x,y,k,hx,hz,h,h'⟩
    exact ⟨(mul_le_mul_of_nonneg_right (by linarith : -c ≤ 0.001) hp.le).trans hl,
      fun _ => (mul_le_mul_of_nonneg_right hc' hp.le).trans hl⟩

theorem rpow_sublinear {q a : ℝ} (hq : q < 1) (ha : 0 < a) :
    ∀ᶠ t : ℝ≥0 in atTop, (t : ℝ)^q ≤ a*t := by
  have hh := (tendsto_rpow_atTop (sub_pos.mpr hq)).comp
    (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  filter_upwards [hh.eventually_ge_atTop (1/a),eventually_gt_atTop 0] with t h ht
  have hp := NNReal.coe_pos.mpr ht
  have he : 1 ≤ (t : ℝ)^(1-q)*a := (div_le_iff₀ ha).mp h
  have hf := mul_le_mul_of_nonneg_left he (rpow_pos_of_pos hp q).le
  rwa [mul_one,← mul_assoc,← rpow_add hp,add_sub_cancel,rpow_one,mul_comm] at hf

theorem far_lower_square (hp : 0 < loss (1/4)) :
    ∃ c : ℝ, 0 < c ∧ c ≤ speed ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ u : ℝ, 1 ≤ u →
      u ≤ (t : ℝ)^(1/8 : ℝ) →
      (clocks t).real {ω | ¬FarLower t c ω} ≤ (6*(2*maxSpeed+1)+1) * exp (-(u^2)) := by
  let c := min 0.0001 (loss (1/4)/8)
  have hc : 0 < c := lt_min (by norm_num) (by positivity)
  have h₁ : c ≤ 0.0001 := min_le_left _ _
  have h₂ : c ≤ loss (1/4)/8 := min_le_right _ _
  obtain ⟨a,ha,hf⟩ := far_direction maxSpeed_pos
    (by linarith [speed_lower_ten] : (2.94 : ℝ)+0.001 ≤ speed+0.99)
  have hg := cone_square_accuracy maxSpeed_pos.le (by norm_num : (0.99 : ℝ) < 1) zero_lt_one
    (by norm_num : (1/8 : ℝ)+1/2 < 3/4) (by norm_num)
  refine ⟨c,hc,by linarith [speed_lower_ten],?_⟩
  filter_upwards [hf,hg,eventually_gt_atTop 0,rpow_sublinear (by norm_num : (3/4 : ℝ) < 1) hc,
    rpow_sublinear (by norm_num : (1/4 : ℝ) < 1) ha] with t hf hg ht he hl u hu hu'
  have hu₂ := pow_le_pow_left₀ (zero_le_one.trans hu) hu' 2
  rw [← rpow_mul_natCast t.coe_nonneg,show (1/8:ℝ)*(↑(2:ℕ):ℝ) = 1/4 by norm_num] at hu₂
  have hf' := hf.trans (exp_le_exp.mpr (by linarith : -a*t ≤ -(u^2)))
  apply le_trans _ ((measureReal_union_le _ _).trans ((add_le_add (hg _ hu hu') hf').trans ?_))
  · apply measureReal_mono _ (measure_ne_top _ _)
    intro ω hn
    by_contra hh
    have h₀ : ConeAccurate t maxSpeed 0.99 (1*(t : ℝ)^(3/4:ℝ)) ω :=
      by_contra fun h' => hh (.inl h')
    rw [one_mul] at h₀
    exact hn (far_panel ht hc (by linarith) (by linarith) he h₀ (fun h' => hh (.inr h')))
  · exact le_of_eq (by ring)

theorem far_lower_of_loss (hp : 0 < loss (1/4)) :
    ∃ c : ℝ, 0 < c ∧ c ≤ speed ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ u : ℝ, 1 ≤ u →
      u ≤ (t : ℝ)^(1/8 : ℝ) →
      (clocks t).real {ω | ¬FarLower t c ω} ≤ (6*(2*maxSpeed+1)+1) * exp (-u) := by
  obtain ⟨c,hc,hc',h⟩ := far_lower_square hp
  refine ⟨c,hc,hc',?_⟩
  filter_upwards [h] with t ht u hu hu'
  have := maxSpeed_pos
  exact (ht u hu hu').trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) (by positivity))

end
end KPZ.Fields
