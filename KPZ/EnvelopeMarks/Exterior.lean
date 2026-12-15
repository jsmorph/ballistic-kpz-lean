module

public import KPZ.EnvelopeMarks.Transfer

@[expose] public section

namespace KPZ.EnvelopeMarks

open MeasureTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Barrier Centered
noncomputable section

variable {t s : ℝ≥0} {x y : ℤ} {n : ℕ} {ξ q p δ L u a : ℝ}

open Fields.Contact
variable {α c θ : ℝ}

private theorem exterior_cost (h : Rates α ξ) (hc : 0 < c)
    (hθ : θ ≤ α + (1-α)*ξ) (ht : 1 ≤ t) (hx : c*t ≤ B t x) :
    (t:ℝ)^θ ≤ 2^(1-ξ) / c^ξ * weight α ξ t x := by
  have hα := (TimeDelay.scale_lower h.positive h.half ht).1
  have ht₀ := (h.allowed ht).time
  have hb := B_nonneg t x
  have ha := realScale_pos α t
  have h₁ : (t:ℝ)^(α + (1-α)*ξ) * c^ξ =
      ((t:ℝ)^α)^(1-ξ) * (c*t)^ξ := by
    rw [←rpow_mul ht₀.le,mul_rpow hc.le ht₀.le]
    rw [show α + (1-α)*ξ = α*(1-ξ)+ξ by ring,rpow_add ht₀]
    ring
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  calc
    _ ≤ (t:ℝ)^(α+(1-α)*ξ) * c^ξ := by
      gcongr
    _ = _ := h₁
    _ ≤ (2*realScale α t)^(1-ξ) * (B t x)^ξ := by
      exact mul_le_mul (rpow_le_rpow (by positivity) hα (by linarith [h.upper]))
        (rpow_le_rpow (by positivity) hx h.pos.le) (by positivity) (by positivity)
    _ = 2^(1-ξ) * (realScale α t * (B t x / realScale α t)^ξ) := by
      rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) ha.le,rpow_sub ha,rpow_one,
        div_rpow hb ha.le]
      ring
    _ ≤ _ := by
      unfold weight relative
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (rpow_le_rpow (by positivity) (le_add_of_nonneg_left zero_le_one) h.pos.le) ha.le)
        (by positivity)

private theorem interior (hq : q < 1) (hδ : 0 < δ)
    (hθ : δ+1/2 < θ) (hθ' : θ ≤ 1) :
    ∀ᶠ t : ℝ≥0 in atTop, ∀ x : ℤ, |(x:ℝ)| ≤ q*t →
      |B t x-(t:ℝ)*loss ((x:ℝ)/t)| ≤ 2*(t:ℝ)^θ ∧
      ((t:ℝ)/2 ≤ |(x:ℝ)| → loss (1/2)/2*t ≤ B t x) := by
  have hl := loss_pos (u := 1/2) (by norm_num) (by norm_num)
  have he := cone_accuracy (le_refl 0) hq zero_lt_one hθ hθ'
  have hg := NNReal.tendsto_coe_atTop.mpr tendsto_id
  filter_upwards [Fields.mean_lower hq,he,hg.eventually (exponential_beats hδ (speed*6) 1),
    hg.eventually_ge_atTop (2/loss (1/2)),eventually_ge_atTop 1] with t h he ha hg ht x hx
  have ht₁ : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have ht₀ := zero_lt_one.trans_le ht₁
  have hh : |(x:ℝ)/t| ≤ q := by rwa [abs_div,abs_of_pos ht₀,div_le_iff₀ ht₀]
  have hp := mul_nonneg t.coe_nonneg (loss_nonneg (hh.trans hq.le))
  have hu := he _ (one_le_rpow ht₁ hδ.le) le_rfl
  rw [mul_zero,zero_add,mul_one,one_mul] at hu
  have h₁ : (clocks t).real {ω | t*loss ((x:ℝ)/t)+(t:ℝ)^θ < Q0 t 0 x ω} ≤
      6*exp (-((t:ℝ)^δ)) := by
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans hu
    intro ω hw hw'
    have hf := (abs_le.mp (AccuratePair.iff.mp (hw' 0 x (by simp) (by simpa using hh))).2).2
    rw [shapeCost,Int.cast_zero,sub_zero] at hf
    exact not_lt_of_ge (by linarith only [hf] : Q0 t 0 x ω ≤ t*loss ((x:ℝ)/t)+(t:ℝ)^θ) hw
  have hm := mean_from_upper (add_nonneg hp (by positivity)) h₁
  have hl' := h _ hx
  have hd : exp (-(reachRate q/2)*(t:ℝ)) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (half_pos (reachRate_pos hq)).le) t.coe_nonneg)
  simp only [id_eq,rpow_one] at ha hg
  constructor
  · have hn := one_le_rpow ht₁ (by linarith : 0 ≤ θ)
    exact abs_le.mpr ⟨by linarith only [hl',hd,hn],by linarith only [hm,ha,hn]⟩
  intro hx'
  have h₀ : 1/2 ≤ |(x:ℝ)/t| := by
    rw [abs_div,abs_of_pos ht₀,le_div_iff₀ ht₀];linarith
  have h₂ := loss_mono ⟨by norm_num,by norm_num⟩ ⟨abs_nonneg _,hh.trans hq.le⟩ h₀
  rw [loss_abs] at h₂
  linarith only [mul_le_mul_of_nonneg_left h₂ ht₀.le,hl',hd,(div_le_iff₀ hl).mp hg]

def Exterior (α ξ q : ℝ) (t : ℝ≥0) (C : ℝ) (ω : Slice) : Prop :=
  ∀ x y : ℤ, |(x:ℝ)| ≤ 2*t → (t:ℝ)/2 ≤ |(y:ℝ)-x| → |(y:ℝ)-x| ≤ q*t →
    |Q0 t x y ω-B t (y-x)| ≤ C*weight α ξ t (y-x)

theorem exterior (h : Rates α ξ) (hq : q < 1) :
    ∃ C δ : ℝ, 1 ≤ C ∧ 0 < δ ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ u : ℝ, 1 ≤ u → u ≤ (t:ℝ)^δ →
      (clocks t).real {ω | ¬Exterior α ξ q t C ω} ≤ 30*exp (-u) := by
  let θ := α + (1-α)*ξ
  let δ := (θ-1/2)/2
  let c := loss (1/2)/2
  have hc : 0 < c := half_pos (loss_pos (by norm_num) (by norm_num))
  have hδ : 0 < δ := half_pos (sub_pos.mpr h.gap)
  have hθ : δ + 1/2 < θ := by unfold δ θ; linarith [h.gap]
  have hθ' : θ ≤ 1 := h.gap_lt.le
  let C := 3*(2^(1-ξ)/c^ξ)
  have he := cone_accuracy (by norm_num : (0:ℝ) ≤ 2) hq zero_lt_one hθ hθ'
  refine ⟨max 1 C,δ,le_max_left _ _,hδ,?_⟩
  filter_upwards [he,interior hq hδ hθ hθ',eventually_ge_atTop 1] with t he hi ht u hu hu'
  have hh := he u hu hu'
  rw [one_mul,show (6:ℝ)*(2*2+1) = 30 by norm_num] at hh
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans hh
  intro ω hw hf
  apply hw
  intro x y hx hy hy'
  have hp := (h.allowed ht).time
  have hz : |((y:ℝ)-x)/t| ≤ q := by rwa [abs_div,abs_of_pos hp,div_le_iff₀ hp]
  have h₀ := (AccuratePair.iff.mp (hf x y hx hz)).2
  obtain ⟨h₁,h₂⟩ := hi (y-x) (by rwa [Int.cast_sub])
  have hw := exterior_cost h hc (le_refl θ) ht (h₂ (by rwa [Int.cast_sub]))
  have hw' := (realScale_pos α t).le.trans (le_weight h.pos.le α t (y-x))
  rw [Int.cast_sub] at h₁
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right 1 C) hw')
  unfold C
  rw [mul_assoc]
  unfold shapeCost at h₀
  linarith only [abs_sub_le (Q0 t x y ω) ((t:ℝ)*loss (((y:ℝ)-x)/t)) (B t (y-x)),
    h₀,abs_sub_comm (B t (y-x)) ((t:ℝ)*loss (((y:ℝ)-x)/t)),h₁,hw]

end
end KPZ.EnvelopeMarks
