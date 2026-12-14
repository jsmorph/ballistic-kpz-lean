module

public import KPZ.Fields.Routes
public import KPZ.Fields.Tiles

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Real

/-- A single fixed-ratio instance of the angular width comparison of Section 18. -/
def AngularContraction : Prop :=
  ∃ K : ℝ≥0, 1 ≤ K ∧ ∀ᶠ t : ℝ≥0 in atTop, 4 * angularWidth t ≤ angularWidth (t/K)

theorem AngularContraction.scale (h : AngularContraction) :
    ∃ K : ℝ≥0, 1 ≤ K ∧ ∀ᶠ t : ℝ≥0 in atTop, 64 * angularWidth t ≤ angularWidth (t/K) := by
  obtain ⟨K,hK,hh⟩ := h
  have ht : Tendsto (fun t : ℝ≥0 => t/K) atTop atTop :=
    tendsto_id.atTop_div_const (zero_lt_one.trans_le hK)
  refine ⟨K*K*K,one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hK hK) hK,?_⟩
  filter_upwards [hh,ht.eventually hh,ht.eventually (ht.eventually hh)] with t h₁ h₂ h₃
  rw [← div_div,← div_div]
  linarith

theorem AngularContraction.shape (h : AngularContraction) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ y : ℤ, |(y : ℝ)| ≤ 32*spatialWidth t →
      |((y : ℝ)-↑(0 : ℤ))/t| ≤ 1/2 ∧ shapeCost t 0 y ≤ K * beta t := by
  obtain ⟨K,hK,h⟩ := h.scale
  have hp := zero_lt_one.trans_le hK
  have hp' := NNReal.coe_pos.mpr hp
  refine ⟨K,hp',?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with t ht ht' y hy
  have hp₀ := NNReal.coe_pos.mpr ht'
  have hr := div_pos ht' hp
  have hu := angularWidth_le_one hr
  have hv : |((y : ℝ)-↑(0 : ℤ))/t| ≤ 32 * angularWidth t := by
    rw [Int.cast_zero,sub_zero,abs_div,abs_of_pos hp₀,div_le_iff₀ hp₀,mul_assoc,
      mul_comm (angularWidth t)]
    exact hy
  have hz := hv.trans (by linarith [angularWidth_pos ht'] : 32*angularWidth t ≤ angularWidth (t/K))
  refine ⟨by linarith,?_⟩
  have hd := (loss_mono ⟨abs_nonneg _,hz.trans hu⟩ (width_mem (beta_div_pos hr).le) hz).trans
    (loss_width_le (beta_div_pos hr).le)
  rw [loss_abs,NNReal.coe_div] at hd
  apply (mul_le_mul_of_nonneg_left hd hp₀.le).trans
  calc
    _ = K * beta (t/K) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (beta_mono hr (div_le_self ht'.le hK)) hp'.le

def NearUpper : Prop :=
  ∃ C p δ : ℝ, 0 < C ∧ 0 < p ∧ 0 < δ ∧ ∀ᶠ t : ℝ≥0 in atTop,
    ∀ u : ℝ, 1 ≤ u → u ≤ (t : ℝ)^δ → ∀ x y : ℤ, |(y : ℝ)-x| ≤ 32 * spatialWidth t →
      (clocks t).real {ω | ¬Affordable t x y (C * beta t * u^p) ω} ≤ C * exp (-u)

theorem affordable_shift (t : ℝ≥0) (x y : ℤ) (e : ℝ) :
    (clocks t).real {ω | ¬Affordable t x y e ω} ≤
      (clocks t).real {ω | ¬Affordable t 0 (y-x) e ω} := by
  apply le_trans _ ((relabel_clocks (Equiv.addRight x) t).measureReal_preimage
    (affordable_measurable t 0 (y-x) e).compl.nullMeasurableSet).le
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hn h
  apply hn
  simpa [Affordable,score_shift] using h

theorem PointTail.near (hp : PointTail) (ha : AngularContraction) : NearUpper := by
  obtain ⟨C,p,δ,hC,hp',hδ,h⟩ := hp
  obtain ⟨K,hK,hk⟩ := ha.shape
  let A := C + 2*K + 6
  have hA : 0 < A := by unfold A; positivity
  have hg := cone_accuracy (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (1/2 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1/8)
    (by norm_num : (1/8 : ℝ)+1/2 < 3/4) (by norm_num)
  refine ⟨A,p,min δ (1/8),hA,hp',by positivity,?_⟩
  filter_upwards [h,hk,hg,eventually_ge_atTop 1] with t h hk hg ht u hu hu' x y hxy
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hb := beta_pos t
  have hu₁ := hu'.trans (rpow_le_rpow_of_exponent_le ht' (min_le_left _ _))
  have hu₂ := hu'.trans (rpow_le_rpow_of_exponent_le ht' (min_le_right _ _))
  obtain ⟨hz,hs⟩ := hk (y-x) (by rwa [Int.cast_sub])
  apply (affordable_shift _ _ _ _).trans
  apply le_trans _ ((measureReal_union_le _ _).trans ((add_le_add (h u hu hu₁ (y-x))
    (hg u hu hu₂)).trans ?_))
  · apply measureReal_mono _ (measure_ne_top _ _)
    intro ω hw
    by_contra he
    have h₁ : NearTest (1/8) t 0 (y-x) (C * beta t * u^p) ω :=
      by_contra fun hn => he (.inl hn)
    have h₂ : ConeAccurate t 0 (1/2) ((1/8)*(t : ℝ)^(3/4 : ℝ)) ω :=
      by_contra fun hn => he (.inr hn)
    obtain ⟨k,hk,hd⟩ := h₂ 0 (y-x) (by simp) hz
    apply hw
    refine ⟨k,hk,?_⟩
    have hl : speed*t - (k : ℝ) - shapeCost t 0 (y-x) ≤
        shapeCost t 0 (y-x) / 8 + C * beta t * u^p := by
      rcases lt_or_ge (shapeCost t 0 (y-x)) ((t : ℝ)^(3/4 : ℝ)) with hv|hv
      · have hh := (abs_le.mp (h₁ hz hv)).2
        rw [Q0,score0_eq hk] at hh
        linarith only [hh]
      have h₃ := zero_lt_one.trans_le hu
      linarith [(abs_le.mp hd).2,show 0 < C * beta t * u^p by positivity]
    have h₃ := mul_le_mul_of_nonneg_left (one_le_rpow hu hp'.le) (mul_pos hK hb).le
    have h₄ := mul_pos hb (rpow_pos_of_pos (zero_lt_one.trans_le hu) p)
    unfold A
    linarith only [hl,hs,h₃,h₄,mul_pos hK hb]
  · rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by unfold A; linarith) (exp_pos _).le

end
end KPZ.Fields
