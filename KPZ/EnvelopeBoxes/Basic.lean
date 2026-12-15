module

public import KPZ.BoxBounds.Rapid

@[expose] public section

namespace KPZ.EnvelopeBoxes

open MeasureTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Barrier PressureBlocks BoxBounds Intervals
noncomputable section

variable {t : ℝ≥0} {m D u s a : ℝ} {x y : ℤ}

/-- The lower bounds sufficient for the saving and crossing estimates. -/
structure Admissible (t : ℝ≥0) (a : ℝ) : Prop where
  base : 1 ≤ t
  one : 1 ≤ a
  lower : beta t ≤ 2*a

theorem Admissible.pos (h : Admissible t a) : 0 < a := zero_lt_one.trans_le h.one

theorem Admissible.time (h : Admissible t a) : 0 < (t:ℝ) :=
  NNReal.coe_pos.mpr (zero_lt_one.trans_le h.base)

theorem Admissible.width_pos (h : Admissible t a) : 0 < widthAt t a :=
  mul_pos h.time (KPZ.width_pos (div_pos h.pos h.time))

theorem Admissible.width_le (h : Admissible t a) : widthAt t a ≤ t :=
  mul_le_of_le_one_right t.coe_nonneg (width_mem (div_pos h.pos h.time).le).2

theorem Admissible.beta {T : ℝ≥0} (h : Admissible t a) (hl : t ≤ T)
    (hu : (T:ℝ) ≤ m*t) : beta T ≤ 2*m*a := by
  have hh := (div_le_div_iff₀ (NNReal.coe_pos.mpr ((zero_lt_one.trans_le h.base).trans_le hl))
    h.time).mp (beta_div_antitone (zero_lt_one.trans_le h.base) hl)
  apply le_of_mul_le_mul_right _ h.time
  exact hh.trans ((mul_le_mul h.lower hu T.coe_nonneg (by have := h.pos; positivity)).trans_eq
    (by ring))

theorem Admissible.shape {T : ℝ≥0} (h : Admissible t a) (hl : t ≤ T)
    (hu : (T:ℝ) ≤ m*t) (hd : D*t ≤ T)
    (hx : |(y:ℝ)-x| ≤ D * widthAt t a) : shapeCost T x y ≤ m*a := by
  have ht := NNReal.coe_pos.mpr ((zero_lt_one.trans_le h.base).trans_le hl)
  have hp := div_pos h.pos h.time
  have hw := width_mem hp.le
  have hz : |((y:ℝ)-x)/T| ≤ width (a/t) := by
    rw [abs_div,abs_of_pos ht,div_le_iff₀' ht]
    rw [widthAt,← mul_assoc] at hx
    exact hx.trans (mul_le_mul_of_nonneg_right hd hw.1)
  have h₁ := (loss_mono ⟨abs_nonneg _,hz.trans hw.2⟩ hw hz).trans (loss_width_le hp.le)
  rw [loss_abs] at h₁
  exact (mul_le_mul_of_nonneg_left h₁ T.coe_nonneg).trans
    ((mul_le_mul_of_nonneg_right hu hp.le).trans_eq (by have := h.time; field_simp))

theorem good_offer {q δ : ℝ} (hq : q < 1) (he : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ T : ℝ≥0 in atTop, ∀ x y : ℤ, |(y:ℝ)-x| ≤ q*T →
      ∀ L : ℝ, 2*shapeCost T x y + C*beta T ≤ L →
      1-δ ≤ (clocks T).real (offer T x y L) := by
  obtain ⟨C,p,θ,hC,hp,hθ,h⟩ := local_of_growth angular_contraction Centered.tail beta_growth
    hq
  have hr := tendsto_exp_neg_atTop_nhds_zero.const_mul C
  rw [mul_zero] at hr
  obtain ⟨v,hv,hv'⟩ := ((eventually_ge_atTop 1).and
    (hr.eventually (gt_mem_nhds he))).exists
  have hv₀ := zero_lt_one.trans_le hv
  refine ⟨1+C*v^p,le_add_of_nonneg_right (by positivity),?_⟩
  have ht := (tendsto_rpow_atTop hθ).comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  filter_upwards [h,ht.eventually_ge_atTop v,eventually_gt_atTop 0] with T h hT ht x y hx L hL
  have hTp := NNReal.coe_pos.mpr ht
  have he := (h v hv hT).trans hv'.le
  have hb : 1-δ ≤ (clocks T).real {ω | cellAccurate T q (C*beta T*v^p) 0 ω} := by
    rw [sub_le_comm,← probReal_compl_eq_one_sub (cellAccurate_measurable _ _ _ _)]
    exact he
  rw [offer_shift T x y (-x),add_neg_cancel]
  refine hb.trans (real_mono_ae ?_)
  filter_upwards [finite_depth T] with ω hd hω
  have hz : |((y:ℝ)-x)/T| ≤ q := by
    rw [abs_div,abs_of_pos hTp,div_le_iff₀ hTp]
    linarith only [hx]
  obtain ⟨k,hk,hs⟩ := hω 0 (zero_mem_cell (cellSize_pos ht)) (y + -x)
    (by simpa [sub_eq_add_neg] using hz)
  simp only [Int.cast_sub,Int.cast_zero,sub_zero,← sub_eq_add_neg] at hs
  have hn := shapeCost_nonneg (hz.trans hq.le)
  rw [shapeCost] at hn hL
  exact (offer_score (hd _)).mpr ⟨k,hk.ge,by linarith only [(abs_le.mp hs).2,hL,hn,beta_pos T]⟩
theorem half_offer :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ T : ℝ≥0 in atTop, ∀ x y : ℤ, |(y:ℝ)-x| ≤ (T:ℝ)/2 →
      ∀ L : ℝ, 2*shapeCost T x y + C*beta T ≤ L →
      1/2 ≤ (clocks T).real (offer T x y L) := by
  obtain ⟨C,hC,h⟩ := good_offer (by norm_num : (1/2:ℝ) < 1) (by norm_num : (0:ℝ) < 1/2)
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with T h x y hx L hL
  exact le_trans (by norm_num : (1/2:ℝ) ≤ 1-1/2) (h x y (by linarith) L hL)

end
end KPZ.EnvelopeBoxes
