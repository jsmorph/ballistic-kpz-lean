module

public import KPZ.FlatProfile.Transform

@[expose] public section

namespace KPZ.FlatProfile

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
open Profiles Calibration Fields Interpolation Intrinsic Intervals Geodesics KPZDirectedLandscape
noncomputable section

variable {n m : ℕ} {w α R δ : ℝ} {η : Timeline} {P : FieldLaw}
  {W A : ℝ≥0 → ℝ} {k : ℝ≥0 → ℕ} {b c : ℝ}


private theorem coe_top : Tendsto (fun t : ℝ≥0 => (t:ℝ)) atTop atTop :=
  NNReal.tendsto_coe_atTop.mpr tendsto_id

private theorem scale_top {f : ℝ≥0 → ℝ} {r : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hf : Tendsto (fun t => f t / (t:ℝ)^r) atTop (𝓝 c)) : Tendsto f atTop atTop := by
  refine (hf.pos_mul_atTop hc ((tendsto_rpow_atTop hr).comp coe_top)).congr' ?_
  filter_upwards [coe_top.eventually (eventually_gt_atTop 0)] with t ht
  exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos ht r).ne'

private theorem rounded_ratio {f : ℝ≥0 → ℝ} {r : ℝ} (hc : 0 < c)
    (hf : Tendsto (fun t => f t / (t:ℝ)^r) atTop (𝓝 c)) (hk : Tendsto k atTop atTop)
    (hr : Tendsto (fun t => (k t:ℝ) / t) atTop (𝓝 1)) :
    Tendsto (fun t => f (k t) / f t) atTop (𝓝 1) := by
  have hs := hr.rpow_const (Or.inl one_ne_zero : (1:ℝ) ≠ 0 ∨ 0 ≤ r)
  have he := ((hf.comp (tendsto_natCast_atTop_atTop.comp hk)).mul hs).div hf hc.ne'
  rw [Real.one_rpow,mul_one,div_self hc.ne'] at he
  refine he.congr' ?_
  filter_upwards [hk.eventually (eventually_gt_atTop 0),
    coe_top.eventually (eventually_gt_atTop 0)] with t hx ht
  simp only [Pi.div_apply,Function.comp_apply,NNReal.coe_natCast,
    Real.div_rpow (Nat.cast_nonneg (k t)) t.coe_nonneg]
  have hm := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hx : (0:ℝ) < k t) r
  have hn := Real.rpow_pos_of_pos ht r
  field_simp

private def multiplier (t : ℝ≥0) (n : ℕ) : Time :=
  if h : 0 < (t : ℝ) / n then ⟨_,h⟩ else unitTime

private theorem multiplier_limit (hr : Tendsto (fun t => (k t:ℝ) / t) atTop (𝓝 1)) :
    Tendsto (fun t => multiplier t (k t)) atTop (𝓝 unitTime) := by
  have ht := hr.inv₀ one_ne_zero
  simp only [inv_one,inv_div] at ht
  refine tendsto_subtype_rng.mpr (ht.congr' ?_)
  filter_upwards [ht.eventually (lt_mem_nhds zero_lt_one)] with t h
  simp [multiplier,h]

private theorem shift_limit (ha : Tendsto A atTop atTop)
    (he : ∀ t, |(k t:ℝ)-t| ≤ 1) :
    Tendsto (fun t => speed*((k t:ℝ)-t)/A t) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (ha.const_div_atTop speed) (Eventually.of_forall (fun _ => norm_nonneg _)) ?_
  filter_upwards [ha.eventually (eventually_gt_atTop 0)] with t ht
  rw [Real.norm_eq_abs,abs_div,abs_of_pos ht,abs_mul,abs_of_pos speed_pos]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right speed_pos.le (he t)) ht.le

private theorem rounded (hb : 0 < b) (hc : 0 < c)
    (ha : Tendsto (fun t => A t / cubeScale t) atTop (𝓝 c))
    (hw : Tendsto (fun t => W t / (t:ℝ)^(2/3:ℝ)) atTop (𝓝 b))
    (hj : TendstoInDistribution (fun n : ℕ => joint n (W n) (A n))
      atTop limit (fun _ => process) (P : Measure Passage))
    (hk : Tendsto k atTop atTop) (hr : Tendsto (fun t => (k t:ℝ)/t) atTop (𝓝 1))
    (he : ∀ t, |(k t:ℝ)-t| ≤ 1) :
    TendstoInDistribution (fun t => boundary t (W t) (A t) (k t))
      atTop limit (fun _ => process) (P : Measure Passage) := by
  have hA := scale_top (by norm_num : (0:ℝ) < 1/3) hc ha
  have hW := scale_top (by norm_num : (0:ℝ) < 2/3) hb hw
  have hi : TendstoInDistribution (fun t => joint (k t) (W (k t)) (A (k t)))
      atTop limit (fun _ => process) (P : Measure Passage) :=
    ⟨fun _ => hj.forall_aemeasurable _,hj.aemeasurable_limit,hj.tendsto.comp hk⟩
  have hm := (rounded_ratio hb hw hk hr).inv₀ one_ne_zero
  simp only [inv_one,inv_div] at hm
  have ht := (multiplier_limit hr).prodMk_nhds ((rounded_ratio hc ha hk hr).prodMk_nhds
    (hm.prodMk_nhds (shift_limit hA he)))
  refine moving hi ht (fun _ => aemeasurable_boundary _ _ _ _) ?_
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ≥0)).comp hk
  filter_upwards [hk.eventually (eventually_gt_atTop 0),
    coe_top.eventually (eventually_gt_atTop 0),
    (hA.comp hn).eventually (eventually_gt_atTop 0),
    (hW.comp hn).eventually (eventually_gt_atTop 0),
    hA.eventually (eventually_gt_atTop 0)] with t hx ht ha hw ha'
  refine move_joint ?_ hw ha ha'
  have ht' := div_pos ht (Nat.cast_pos.mpr hx)
  simp [multiplier,ht',mul_div_cancel₀ _ (Nat.cast_pos.mpr hx : (0:ℝ) < k t).ne']

theorem real_of_integer (hb : 0 < b) (hc : 0 < c)
    (ha : Tendsto (fun t => A t / cubeScale t) atTop (𝓝 c))
    (hw : Tendsto (fun t => W t / (t:ℝ)^(2/3:ℝ)) atTop (𝓝 b))
    (hj : TendstoInDistribution (fun n : ℕ => joint n (W n) (A n))
      atTop limit (fun _ => process) (P : Measure Passage)) :
    TendstoInDistribution (fun t => realJoint t (W t) (A t))
      atTop limit (fun _ => process) (P : Measure Passage) := by
  let n (t : ℝ≥0) := ⌊(t:ℝ)⌋₊
  have hn : Tendsto n atTop atTop := tendsto_nat_floor_atTop.comp coe_top
  have hd : Tendsto (fun t => (n t:ℝ)/t) atTop (𝓝 1) :=
    tendsto_nat_floor_div_atTop.comp coe_top
  have hu : Tendsto (fun t => ((n t+1:ℕ):ℝ)/t) atTop (𝓝 1) := by
    simpa [add_div] using hd.add (coe_top.const_div_atTop 1)
  have hl (t : ℝ≥0) : (n t:ℝ) ≤ t := Nat.floor_le t.coe_nonneg
  have hr (t : ℝ≥0) : (t:ℝ) < n t + 1 := Nat.lt_floor_add_one _
  refine sandwich (rounded hb hc ha hw hj hn hd ?_)
    (rounded hb hc ha hw hj ((tendsto_add_atTop_nat 1).comp hn) hu ?_)
    (fun _ => aemeasurable_boundary _ _ _ _) ?_
  · intro t
    rw [abs_le]
    constructor <;> linarith [hl t,hr t]
  · intro t
    simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one,abs_le]
    constructor <;> linarith [hl t,hr t]
  filter_upwards [(scale_top (by norm_num : (0:ℝ) < 1/3) hc ha).eventually
    (eventually_gt_atTop 0)] with t ht
  apply between_boundary _ _ _ ht.le
  · exact NNReal.coe_le_coe.mp (by simpa using hl t)
  · exact NNReal.coe_le_coe.mp (by simpa using (hr t).le)

end

end KPZ.FlatProfile
