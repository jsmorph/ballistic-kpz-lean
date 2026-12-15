module

public import KPZ.FlatProfile.RealGrid

@[expose] public section

namespace KPZ.Landscape

open MeasureTheory Filter Set Topology Real
open scoped NNReal ENNReal
open KPZDirectedLandscape Fields Calibration Intervals Intrinsic Interpolation Geodesics
open Comparison.Endpoint
noncomputable section

variable {K : Set R4up} {W : ℝ≥0 → ℝ} {w L δ : ℝ} {t : ℝ≥0} {η : Timeline} {i : Vertex}

/-- Every interpolation corner used on K by the time-reversed deposition field
has positive duration and a reachable endpoint. -/
def Reaches (K : Set R4up) (t : ℝ≥0) (w : ℝ) (η : Timeline) : Prop :=
  ∀ i : Vertex, (∃ z ∈ K, Corners (Interpolation.scale w t (Laws.invert z).1) i) →
    i.2.1 < i.2.2.2 ∧ passageScore i.1 i.2.2.1 (η (i.2.1,i.2.2.2)) ≠ ⊥

theorem measurable_reaches (K : Set R4up) (t : ℝ≥0) (w : ℝ) :
    MeasurableSet {η | Reaches K t w η} := by
  unfold Reaches
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => (MeasurableSet.const _).imp ?_
  rw [Set.ofPred_and]
  exact (MeasurableSet.const _).inter
    ((measurable_unreachable _ _).preimage (measurable_pi_apply _)).compl

theorem Reaches.realLayer (h : Reaches K t w η) (α : ℝ) {g : Vertex → ℝ}
    (hg : ∀ i : Vertex, i.2.1 < i.2.2.2 → ∀ k : ℕ,
      passageScore i.1 i.2.2.1 (η (i.2.1,i.2.2.2)) = ↑k → g i = k)
    (z : R4up) (hz : z ∈ K) :
    FlatProfile.realLayer t w α η z = rectangle (Interpolation.scale w t (Laws.invert z).1)
      (fun i => (g i - speed * duration i.2.1 i.2.2.2)/α) := by
  change rectangle _ (fun i => Intrinsic.value α i η) = _
  apply rectangle_congr
  intro i hi
  obtain ⟨hlt,hr⟩ := h i ⟨z,hz,hi⟩
  obtain ⟨k,hk⟩ := WithBot.ne_bot_iff_exists.mp hr
  rw [hg i hlt k hk.symm]
  change (-α⁻¹) * raw i η = _
  rw [Intrinsic.raw,ite_eq_left hlt,Q0,score0_eq hk.symm,div_eq_mul_inv]
  ring

private def box (L t : ℝ) : Finset Vertex :=
  let r : ℤ := ⌈1+L*t⌉₊
  let I := Finset.Icc (-r) r
  I ×ˢ I ×ˢ I ×ˢ I

private theorem card_box (hL : 1 ≤ L) (ht : 1 ≤ (t:ℝ)) :
    ((box L t).card : ℝ) ≤ ((5+2*L)*t)^4 := by
  let r : ℕ := ⌈1+L*t⌉₊
  let I := Finset.Icc (-(r:ℤ)) (r:ℤ)
  have hc : I.card = 2*r+1 := by unfold I; rw [Int.card_Icc]; omega
  have hr : (r : ℝ) < 1+L*t+1 := Nat.ceil_lt_add_one (by positivity)
  have hh : (I.card:ℝ) ≤ (5+2*L)*t := by rw [hc]; push_cast; linarith
  change ((I ×ˢ I ×ˢ I ×ˢ I).card:ℝ) ≤ _
  simp only [Finset.card_product,Nat.cast_mul]
  rw [show (I.card:ℝ) * (I.card * (I.card * (I.card:ℝ))) = (I.card:ℝ)^4 by ring]
  gcongr

private theorem coordinate {x y : ℝ} {j : ℤ} (hx : |x| ≤ L) (hj : Corner (y*x) j) :
    |(j:ℝ)| ≤ 1+|y| * L := by
  have hh := (abs_sub_abs_le_abs_sub (j:ℝ) (y*x)).trans hj.close
  rw [abs_mul] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left hx (abs_nonneg y)]

private theorem coverage (hL : 1 ≤ L) (hδ : δ ≤ 1) (hcut : 1+|w| * L ≤ δ*t/4)
    {z : R4up} (hn : ‖z.val‖ ≤ L) (hg : 2*δ ≤ z.val.2.2.2-z.val.2.1)
    (hi : Corners (Interpolation.scale w t z.val) i) :
    i ∈ box L t ∧ δ*t ≤ (i.2.2.2:ℝ)-i.2.1 ∧ |(i.2.2.1:ℝ)-i.1| ≤ δ*t/2 := by
  simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff] at hn
  obtain ⟨hx,hs,hy,hu⟩ := hi
  have h₀ := coordinate hn.1 hx
  have h₁ := coordinate hn.2.1 hs
  have h₂ := coordinate hn.2.2.1 hy
  have h₃ := coordinate hn.2.2.2 hu
  rw [abs_of_nonneg t.coe_nonneg] at h₁ h₃
  have hw : 1+|w| * L ≤ 1+(t:ℝ)*L := by
    linarith only [hcut,mul_le_mul_of_nonneg_right hδ t.coe_nonneg,
      mul_le_mul_of_nonneg_left hL t.coe_nonneg,t.coe_nonneg]
  have mem {j : ℤ} (h : |(j:ℝ)| ≤ 1+(t:ℝ)*L) :
      j ∈ Finset.Icc (-(⌈1+L*t⌉₊:ℤ)) (⌈1+L*t⌉₊:ℤ) := by
    rw [mul_comm (t:ℝ) L] at h
    rw [Finset.mem_Icc]
    exact_mod_cast abs_le.mp (h.trans (Nat.le_ceil _))
  refine ⟨Finset.mem_product.mpr ⟨mem (h₀.trans hw), Finset.mem_product.mpr
    ⟨mem h₁, Finset.mem_product.mpr ⟨mem (h₂.trans hw),mem h₃⟩⟩⟩,?_,?_⟩
  · have h₄ : |(i.2.1:ℝ)-t*z.val.2.1| ≤ 1 := hs.close
    have h₅ : |(i.2.2.2:ℝ)-t*z.val.2.2.2| ≤ 1 := hu.close
    have hp : 0 ≤ |w| * L := by positivity
    linarith only [hcut,hp,(abs_le.mp h₄).2,(abs_le.mp h₅).1,
      mul_le_mul_of_nonneg_left hg t.coe_nonneg]
  linarith only [hcut,h₀,h₂,abs_sub (i.2.2.1:ℝ) i.1]

private theorem grid_bound (hL : 1 ≤ L) (hd : 0 < δ) (hδ : δ ≤ 1)
    (hk : ∀ z ∈ K, ‖(Laws.invert z).1‖ ≤ L ∧
      2*δ ≤ (Laws.invert z).1.2.2.2 - (Laws.invert z).1.2.1)
    (ht : 1 ≤ (t:ℝ)) (hcut : 1+|w| * L ≤ δ*t/4) :
    process.real {η | ¬ Reaches K t w η} ≤ ((5+2*L)*t)^4 * exp (-(δ/16)*t) := by
  classical
  let S := (box L t).filter fun i => ∃ z ∈ K, Corners (Interpolation.scale w t (Laws.invert z).1) i
  let P (i : Vertex) (η : Timeline) :=
    i.2.1 < i.2.2.2 ∧ passageScore i.1 i.2.2.1 (η (i.2.1,i.2.2.2)) ≠ ⊥
  have hc {i : Vertex} {z : R4up} (hz : z ∈ K)
      (hi : Corners (Interpolation.scale w t (Laws.invert z).1) i) :=
    coverage hL hδ hcut (hk z hz).1 (hk z hz).2 hi
  have hS (i : Vertex) (hi : i ∈ S) :
      Comparison.Endpoint.Except process (exp (-(δ/16)*t)) (P i) := by
    obtain ⟨_,z,hz,hi⟩ := Finset.mem_filter.mp hi
    obtain ⟨_,hl,hdist⟩ := hc hz hi
    have hf : (i.2.1:ℝ) < i.2.2.2 :=
      sub_pos.mp ((mul_pos hd (zero_lt_one.trans_le ht)).trans_le hl)
    rw [← span hf.le] at hl
    have he : Comparison.Endpoint.Except (clocks (duration i.2.1 i.2.2.2))
        (exp (-(δ/16)*t)) (fun ω => passageScore i.1 i.2.2.1 ω ≠ ⊥) := by
      simp only [Comparison.Endpoint.Except,ne_eq,not_not]
      refine (inaccessible_le (span_pos hf) (show (1/2:ℝ) < 1 by norm_num)
        (hdist.trans (by linarith only [hl]))).trans ?_
      apply exp_le_exp.mpr
      unfold reachRate
      linarith only [hl]
    exact (he.pull (clock_law _ _)).imp fun _ h => ⟨Int.cast_lt.mp hf,h⟩
  have ha : Comparison.Endpoint.Except process ((S.card:ℝ)*exp (-(δ/16)*t))
      (Reaches K t w) := by
    apply (Drift.all_except hS).imp
    rintro η h i ⟨z,hz,hi⟩
    exact h i (Finset.mem_filter.mpr ⟨(hc hz hi).1,z,hz,hi⟩)
  exact ha.mono (mul_le_mul_of_nonneg_right
    (le_trans (Nat.cast_le.mpr (Finset.card_filter_le _ _)) (card_box hL ht)) (exp_pos _).le)

private theorem sublinear_window
    (hw : Tendsto (fun t => W t / t) atTop (𝓝 0)) (L : ℝ) (hd : 0 < δ) :
    ∀ᶠ t : ℝ≥0 in atTop, 1 ≤ (t:ℝ) ∧ 1+|W t| * L ≤ δ*t/4 := by
  have top : Tendsto (fun t : ℝ≥0 => (t:ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hcut : Tendsto (fun t => (1+|W t| * L)/(t:ℝ)) atTop (𝓝 0) := by
    simpa only [abs_zero,zero_mul,add_zero,add_div,mul_div_right_comm _ L,
      abs_div,abs_of_nonneg (NNReal.coe_nonneg _)] using
      (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop top).add (hw.abs.mul_const L)
  filter_upwards [top.eventually_ge_atTop 1,hcut.eventually (ge_mem_nhds
    (show (0:ℝ) < δ/4 by positivity))] with t ht h
  exact ⟨ht,by linarith only [(div_le_iff₀ (zero_lt_one.trans_le ht)).mp h]⟩

theorem reach_compact (hw : Tendsto (fun t => W t / t) atTop (𝓝 0)) (hK : IsCompact K) :
    Tendsto (fun t => process.real {η | ¬ Reaches K t (W t) η}) atTop (𝓝 0) := by
  rcases K.eq_empty_or_nonempty with h|hne
  · simp [h,Reaches]
  obtain ⟨L,δ,hL,hd,hδ,hk⟩ := compact_window (hK.image Laws.invert.continuous)
    (hne.image Laws.invert)
  have top : Tendsto (fun t : ℝ≥0 => (t:ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hdec : Tendsto (fun t : ℝ≥0 => ((5+2*L)*t)^4 * exp (-(δ/16)*t)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,rpow_natCast,mul_pow,mul_assoc,mul_zero] using
      ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((4:ℕ):ℝ) (δ/16) (by positivity)).comp
        top).const_mul ((5+2*L)^4)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hdec (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [sublinear_window hw L hd] with t h
  exact grid_bound hL hd hδ (fun z hz => hk _ (mem_image_of_mem _ hz)) h.1 h.2

private theorem power_sublinear :
    Tendsto (fun t : ℝ≥0 => (t:ℝ)^(2/3:ℝ) / t) atTop (𝓝 0) := by
  have top : Tendsto (fun t : ℝ≥0 => (t:ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.mpr tendsto_id
  refine ((tendsto_rpow_neg_atTop (show (0:ℝ)<1/3 by norm_num)).comp top).congr' ?_
  filter_upwards [top.eventually_gt_atTop 0] with t h
  simp only [Function.comp_apply,show -(1/3:ℝ) = 2/3-1 by norm_num,rpow_sub_one h.ne']

theorem fixed_sublinear (b : ℝ) :
    Tendsto (fun t : ℝ≥0 => b*(t:ℝ)^(2/3:ℝ) / t) atTop (𝓝 0) := by
  simpa only [mul_div_assoc,mul_zero] using power_sublinear.const_mul b

theorem intrinsic_sublinear :
    Tendsto (fun t : ℝ≥0 => (12:ℝ)^(1/6:ℝ)*spatialWidth t / t) atTop (𝓝 0) := by
  obtain ⟨_,_,_,b,_,_,_,_,_,_,_,_,_,_,_,_,hw,_⟩ := fixed_units
  rw [← mul_zero b]
  refine (hw.mul power_sublinear).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t h
  rw [← mul_div_assoc,div_mul_cancel₀ _ (rpow_pos_of_pos (NNReal.coe_pos.mpr h) _).ne']

theorem reach_intrinsic (hK : IsCompact K) :
    Tendsto (fun t => process.real {η | ¬ Reaches K t
      ((12:ℝ)^(1/6:ℝ)*spatialWidth t) η}) atTop (𝓝 0) :=
  reach_compact intrinsic_sublinear hK

theorem reach_fixed (b : ℝ) (hK : IsCompact K) :
    Tendsto (fun t => process.real {η | ¬ Reaches K t
      (b*(t:ℝ)^(2/3:ℝ)) η}) atTop (𝓝 0) :=
  reach_compact (fixed_sublinear b) hK

variable {J : Set ℝ} {ω : Slice}

/-- Reachability on the one-dimensional interpolation grid at exact elapsed time. -/
def PointReaches (J : Set ℝ) (w : ℝ) (ω : Slice) : Prop :=
  ∀ y ∈ J, ∀ i : ℤ, Corner (w*y) i → PointSource.kernel 0 i ω ≠ ⊥

theorem point_reaches_nullMeasurable (J : Set ℝ) (t : ℝ≥0) (w : ℝ) :
    NullMeasurableSet {ω | PointReaches J w ω} (clocks t) := by
  have hm : MeasurableSet {ω | ∀ i : ℤ, (∃ y ∈ J, Corner (w*y) i) →
      passageScore i 0 (reverse ω) ≠ ⊥} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => (MeasurableSet.const _).imp
      ((measurable_unreachable i 0).preimage (reverse_clocks t).measurable).compl
  refine hm.nullMeasurableSet.congr (eventuallyEqSet_iff.mpr ?_)
  filter_upwards [PointSource.kernel_ae t] with ω hω
  simp only [PointReaches,hω]
  exact ⟨fun h y hy i hi => h i ⟨y,hy,hi⟩,by rintro h i ⟨y,hy,hi⟩; exact h y hy i hi⟩

theorem joint_reaches_nullMeasurable (K : Set R4up) (J : Set ℝ) (t : ℝ≥0) (w : ℝ) :
    NullMeasurableSet {η | Reaches K t w η ∧ PointReaches J w (FlatProfile.realClocks t η)}
      process :=
  (measurable_reaches K t w).nullMeasurableSet.inter
    ((point_reaches_nullMeasurable J t w).preimage
      (FlatProfile.realClocks_law t).quasiMeasurePreserving)

theorem PointReaches.realPoint (h : PointReaches J w ω) (t : ℝ≥0) (α : ℝ)
    {g : ℤ → ℝ} (hg : ∀ i : ℤ, ∀ k : ℕ, PointSource.kernel 0 i ω = ↑k → g i = k)
    (y : ℝ) (hy : y ∈ J) :
    FlatProfile.realPoint t w α ω y = FlatProfile.realGrid t w α g y := by
  have he (i : ℤ) (hi : Corner (w*y) i) :
      (↑((PointSource.kernel 0 i ω).unbotD 0) : ℝ) = g i := by
    obtain ⟨k,hk⟩ := WithBot.ne_bot_iff_exists.mp (h y hy i hi)
    rw [hg i k hk.symm,← hk,WithBot.unbotD_coe]
  simp only [FlatProfile.realPoint,FlatProfile.realGrid,ContinuousMap.coe_mk,line,
    he _ (Or.inl rfl),he _ (Or.inr rfl)]

private theorem point_bound (hJ : ∀ y ∈ J, |y| ≤ L) (ht : 1 ≤ (t:ℝ))
    (hc : 1+|w| * L ≤ 1*t/4) :
    (clocks t).real {ω | ¬ PointReaches J w ω} ≤ 2*t * exp (-(1/16:ℝ)*t) := by
  let m : ℤ := ⌊(t:ℝ)/2⌋
  let S := Finset.Icc (-m) m
  have hm : (m:ℝ) ≤ t/2 := Int.floor_le _
  have h₀ : 0 ≤ m := Int.floor_nonneg.mpr (by positivity)
  have hcard : (S.card:ℝ) ≤ 2*t := by
    have he : (S.card:ℤ) = m+1-(-m) := by
      unfold S
      rw [Int.card_Icc,Int.toNat_of_nonneg (by omega)]
    have he' : (S.card:ℝ) = (m:ℝ)+1-(-m) := by exact_mod_cast he
    linarith only [ht,hm,he']
  have hS (i : ℤ) (hi : i ∈ S) :
      Comparison.Endpoint.Except (clocks t) (exp (-(1/16:ℝ)*t))
        (fun ω => passageScore i 0 ω ≠ ⊥) := by
    have hl : |(i:ℝ)| ≤ m := by exact_mod_cast abs_le.mpr (Finset.mem_Icc.mp hi)
    simp only [Comparison.Endpoint.Except,ne_eq,not_not]
    simpa only [reachRate,show ((1-(1/2:ℝ))^2/4) = 1/16 by norm_num] using
      inaccessible_le (t := t) (i := i) (j := 0) (NNReal.coe_pos.mp (zero_lt_one.trans_le ht))
        (show (1/2:ℝ) < 1 by norm_num) (by rw [Int.cast_zero,zero_sub,abs_neg]; linarith)
  have ha : Comparison.Endpoint.Except (clocks t) ((S.card:ℝ)*exp (-(1/16:ℝ)*t))
      (PointReaches J w) := by
    apply ((Drift.all_except (P := fun i ω => passageScore i 0 ω ≠ ⊥) hS).pull
      (reverse_clocks t)).eventually
    filter_upwards [PointSource.kernel_ae t] with ω hω h y hy i hi
    rw [hω]
    apply h i
    have he := coordinate (hJ y hy) hi
    have hm' : |i| ≤ m := Int.le_floor.mpr (by rw [Int.cast_abs]; linarith)
    exact Finset.mem_Icc.mpr (abs_le.mp hm')
  exact ha.mono (mul_le_mul_of_nonneg_right hcard (exp_pos _).le)

theorem reach_point (hw : Tendsto (fun t => W t / t) atTop (𝓝 0)) (hJ : IsCompact J) :
    Tendsto (fun t => (clocks t).real {ω | ¬ PointReaches J (W t) ω}) atTop (𝓝 0) := by
  obtain ⟨L,hL⟩ := hJ.exists_bound_of_continuousOn
    (show ContinuousOn (fun y : ℝ => y) J from continuous_id.continuousOn)
  have top : Tendsto (fun t : ℝ≥0 => (t:ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hdec : Tendsto (fun t : ℝ≥0 => 2*t * exp (-(1/16:ℝ)*t)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,rpow_one,mul_assoc,mul_zero] using
      ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (1/16) (by norm_num)).comp top).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hdec (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [sublinear_window hw L zero_lt_one] with t h
  exact point_bound (by simpa only [Real.norm_eq_abs] using hL) h.1 h.2

theorem reach_joint (hw : Tendsto (fun t => W t / t) atTop (𝓝 0))
    (hK : IsCompact K) (hJ : IsCompact J) :
    Tendsto (fun t => process.real {η | ¬ (Reaches K t (W t) η ∧
      PointReaches J (W t) (FlatProfile.realClocks t η))}) atTop (𝓝 0) := by
  have hd := (reach_compact hw hK).add (reach_point hw hJ)
  rw [add_zero] at hd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hd (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  exact Eventually.of_forall fun t =>
    Comparison.Endpoint.Except.and
      (show Comparison.Endpoint.Except process _ (Reaches K t (W t)) from le_rfl)
      ((show Comparison.Endpoint.Except (clocks t) _ (PointReaches J (W t))
        from le_rfl).pull (FlatProfile.realClocks_law t))

end
end KPZ.Landscape
