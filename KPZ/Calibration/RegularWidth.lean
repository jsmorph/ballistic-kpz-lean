module

public import KPZ.Calibration.SpatialWidth
public import KPZ.Calibration.Pressure

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

def RegularLoss : Prop :=
  ∀ z : ℝ, 0 < z → Tendsto (fun x => loss (z*x) / loss x) (𝓝[>] 0) (𝓝 (z^2))

theorem RegularLoss.pos (h : RegularLoss) {x : ℝ} (hx : 0 < x) (hu : x ≤ 1) :
    0 < loss x := by
  have hl := (h 1 one_pos).eventually (lt_mem_nhds (show (0 : ℝ) < 1^2 by norm_num))
  obtain ⟨y,hy,hy'⟩ := (hl.and ((nhdsGT_basis (0 : ℝ)).mem_of_mem hx)).exists
  have h1 : |y| ≤ 1 := by rw [abs_of_pos hy'.1]; exact hy'.2.le.trans hu
  have h2 : 0 < loss y :=
    (loss_nonneg h1).lt_of_ne fun he => by simp [← he] at hy
  exact h2.trans_le (loss_mono ⟨hy'.1.le,hy'.2.le.trans hu⟩ ⟨hx.le,hu⟩ hy'.2.le)

theorem width_tendsto (hp : ∀ x : ℝ, 0 < x → x ≤ 1 → 0 < loss x) :
    Tendsto width (𝓝[>] 0) (𝓝[>] 0) := by
  have h0 : ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b := eventually_mem_nhdsWithin
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,h0.mono fun _ hb => width_pos hb⟩
  apply tendsto_order.mpr
  refine ⟨fun a ha => h0.mono fun b hb => ha.trans (width_pos hb),?_⟩
  intro a ha
  have hm := lt_min ha zero_lt_one
  have hl := hp _ hm (min_le_right a 1)
  filter_upwards [h0,(gt_mem_nhds hl).filter_mono nhdsWithin_le_nhds] with b hb hb'
  apply lt_of_lt_of_le _ (min_le_left a 1)
  exact lt_of_not_ge fun he => hb'.not_ge ((loss_mono
    ⟨hm.le,min_le_right _ _⟩ (width_mem hb.le) he).trans (loss_width_le hb.le))

theorem beta_div_tendsto_pos :
    Tendsto (fun t : ℝ≥0 => beta t / (t : ℝ)) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨beta_div_tendsto,(eventually_gt_atTop 0).mono
    fun _ ht => beta_div_pos ht⟩

theorem RegularLoss.angular_tendsto (h : RegularLoss) :
    Tendsto angularWidth atTop (𝓝[>] 0) :=
  (width_tendsto fun _ hx hu => h.pos hx hu).comp beta_div_tendsto_pos

theorem spatialWidth_tendsto (hg : Calibration.BetaGrowth) :
    Tendsto spatialWidth atTop atTop :=
  tendsto_atTop_mono' _ ((eventually_ge_atTop 1).mono fun _ ht => spatialWidth_lower ht)
    (hg.tendsto.atTop_div_const speed_pos)

theorem RegularLoss.sublevel_limit (h : RegularLoss) {ι : Type*} {l : Filter ι}
    {x y : ι → ℝ} (hx : Tendsto x l (𝓝[>] 0)) (hy : Tendsto y l (𝓝[>] 0))
    {a : ℝ} (ha : 0 < a) (hr : Tendsto (fun i => x i / y i) l (𝓝 (a^2))) :
    Tendsto (fun i => width (x i) / width (y i)) l (𝓝 a) := by
  have hw := (width_tendsto fun _ hx hu => h.pos hx hu).comp hy
  have h1 := h.pos one_pos le_rfl
  have he (p : ι → ℝ) (hp : Tendsto p l (𝓝[>] 0)) :
      ∀ᶠ i in l, 0 < p i ∧ loss (width (p i)) = p i := by
    filter_upwards [hp.eventually ((nhdsGT_basis 0).mem_of_mem h1)] with i hi
    exact ⟨hi.1,loss_width hi.1.le hi.2.le⟩
  have hb (b : ℝ) : ∀ᶠ i in l, b*width (y i) ≤ 1 := by
    have hl := (tendsto_nhdsWithin_iff.mp hw).1.const_mul b
    rw [mul_zero] at hl
    exact (hl.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h' => h'.le
  apply tendsto_order.mpr
  constructor
  · intro b hba
    rcases le_or_gt b 0 with hb'|hb'
    · filter_upwards [he x hx,he y hy] with i hi hj
      exact hb'.trans_lt (div_pos (width_pos hi.1) (width_pos hj.1))
    have hl := ((h b hb').comp hw).eventually_lt hr ((sq_lt_sq₀ hb'.le ha.le).mpr hba)
    filter_upwards [he x hx,he y hy,hb b,hl] with i hi hj hk hu
    simp only [Function.comp_apply,hj.2,div_lt_div_iff_of_pos_right hj.1] at hu
    rw [lt_div_iff₀ (width_pos hj.1)]
    by_contra! h'
    have hmono := loss_mono (width_mem hi.1.le)
      ⟨mul_nonneg hb'.le (width_pos hj.1).le,hk⟩ h'
    exact hu.not_ge (hi.2.ge.trans hmono)
  · intro b hba
    have hb' := ha.trans hba
    have hl := hr.eventually_lt ((h b hb').comp hw) ((sq_lt_sq₀ ha.le hb'.le).mpr hba)
    filter_upwards [he x hx,he y hy,hb b,hl] with i hi hj hk hu
    simp only [Function.comp_apply,hj.2,div_lt_div_iff_of_pos_right hj.1] at hu
    rw [div_lt_iff₀ (width_pos hj.1)]
    exact lt_of_not_ge fun h' => hu.not_ge ((loss_mono
      ⟨mul_nonneg hb'.le (width_pos hj.1).le,hk⟩ (width_mem hi.1.le) h').trans_eq hi.2)

theorem RegularLoss.scaled_loss (h : RegularLoss) (z : ℝ) (hz : 0 < z) :
    Tendsto (fun t : ℝ≥0 => t * loss (z*angularWidth t) / beta t) atTop (𝓝 (z^2)) := by
  refine ((h z hz).comp h.angular_tendsto).congr' ?_
  filter_upwards [eventually_gt_atTop 0,beta_div_tendsto.eventually
    (gt_mem_nhds (h.pos one_pos le_rfl))] with t ht hu
  simp only [Function.comp_apply,angularWidth,loss_width (beta_div_pos ht).le hu.le]
  rw [div_div_eq_mul_div,mul_comm]

theorem regularLoss_of_scaled_loss
    (h : ∀ z : ℝ, 0 < z →
      Tendsto (fun t : ℝ≥0 => t * loss (z*angularWidth t) / beta t) atTop (𝓝 (z^2))) :
    RegularLoss := by
  have hp (x : ℝ) (hx : 0 < x) (hu : x ≤ 1) : 0 < loss x := by
    obtain ⟨t,ht,hh⟩ := ((eventually_gt_atTop 0).and
      ((h x hx).eventually (lt_mem_nhds (sq_pos_of_pos hx)))).exists
    have h1 := pos_of_mul_pos_right ((div_pos_iff_of_pos_right (Calibration.beta_pos _)).mp hh)
      (NNReal.coe_nonneg _)
    exact h1.trans_le (loss_mono ⟨(mul_pos hx (angularWidth_pos ht)).le,
      (mul_le_of_le_one_right hx.le (angularWidth_le_one ht)).trans hu⟩ ⟨hx.le,hu⟩
      (mul_le_of_le_one_right hx.le (angularWidth_le_one ht)))
  have hw := (tendsto_nhdsWithin_iff.mp ((width_tendsto hp).comp beta_div_tendsto_pos)).1
  intro z hz
  apply tendsto_iff_eventually.mpr
  intro p h'
  obtain ⟨a,ha⟩ := eventually_atTop.mp ((eventually_gt_atTop 0).and
    (((h z hz).eventually h').and (beta_div_tendsto.eventually (gt_mem_nhds (hp 1 one_pos le_rfl)))))
  have ha' := (ha a le_rfl).1
  filter_upwards [(nhdsGT_basis 0).mem_of_mem (angularWidth_pos ha')] with x hx
  obtain ⟨b,hb,hb'⟩ := ((eventually_ge_atTop a).and (hw.eventually (gt_mem_nhds hx.1))).exists
  have hc : ContinuousOn angularWidth (Set.Icc a b) :=
    continuousOn_of_forall_continuousAt fun _ ht => angularWidth_continuous (ha'.trans_le ht.1)
  obtain ⟨t,ht,rfl⟩ := intermediate_value_Icc' hb hc
    (show x ∈ Set.Icc (angularWidth b) (angularWidth a) from ⟨hb'.le,hx.2.le⟩)
  obtain ⟨ht',ht'',hd⟩ := ha t ht.1
  rw [angularWidth,loss_width (beta_div_pos ht').le hd.le,div_div_eq_mul_div,mul_comm]
  exact ht''

theorem RegularLoss.angular_ratio (h : RegularLoss) {u : ℝ≥0} (hu : 0 < u)
    (hr : Tendsto (fun t => beta (u*t) / beta t) atTop (𝓝 (cubeScale u))) :
    Tendsto (fun t => angularWidth (u*t) / angularWidth t) atTop (𝓝 (1/cubeScale u)) := by
  have hc := cubeScale_pos hu
  refine h.sublevel_limit (beta_div_tendsto_pos.comp (tendsto_id.const_mul_atTop hu))
    beta_div_tendsto_pos (one_div_pos.mpr hc) ?_
  have he : (1/cubeScale u)^2 = cubeScale u / (u : ℝ) := by
    rw [← cubeScale_cube u]
    field_simp
  rw [he]
  refine (hr.div_const (u : ℝ)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp only [Function.comp_apply,id_eq,NNReal.coe_mul]
  field_simp

theorem RegularLoss.spatial_ratio (h : RegularLoss) {u : ℝ≥0} (hu : 0 < u)
    (hr : Tendsto (fun t => beta (u*t) / beta t) atTop (𝓝 (cubeScale u))) :
    Tendsto (fun t => spatialWidth (u*t) / spatialWidth t) atTop (𝓝 (cubeScale u ^ 2)) := by
  have he : cubeScale u ^ 2 = (u : ℝ) * (1 / cubeScale u) := by
    rw [← cubeScale_cube u]
    have hc := cubeScale_pos hu
    field_simp
  rw [he]
  refine ((h.angular_ratio hu hr).const_mul (u : ℝ)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp only [spatialWidth,NNReal.coe_mul]
  field_simp

end
end KPZ
