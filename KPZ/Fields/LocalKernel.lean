module

public import KPZ.Fields.LogCost

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration

variable {t : ℝ≥0} {α q C D E L u p : ℝ} {ω : Slice}

theorem WindowTail.away (hw : WindowTail) :
    ∀ᶠ t : ℝ≥0 in atTop, ∀ x y : ℤ, 1/4 ≤ |((y : ℝ)-x)/t| → |((y : ℝ)-x)/t| ≤ 1 →
      (t : ℝ)^(3/4 : ℝ) ≤ shapeCost t x y := by
  have h₀ := hw.loss_pos (by norm_num : (0 : ℝ) < 1/4) (by norm_num)
  have h := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/4)).comp
    (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  filter_upwards [h.eventually_ge_atTop (1/loss (1/4)),eventually_gt_atTop 0]
    with t he ht x y hx hy
  have hp := NNReal.coe_pos.mpr ht
  have he' : 1 ≤ (t : ℝ)^(1/4 : ℝ) * loss (1/4) := (div_le_iff₀ h₀).mp he
  have hl := loss_mono (show (1/4 : ℝ) ∈ Set.Icc 0 1 by norm_num) ⟨abs_nonneg _,hy⟩ hx
  rw [loss_abs] at hl
  apply le_trans _ (mul_le_mul_of_nonneg_left hl hp.le)
  have hh := mul_le_mul_of_nonneg_left he' (rpow_pos_of_pos hp (3/4)).le
  rwa [mul_one,← mul_assoc,← rpow_add hp,show (3/4 : ℝ) + 1/4 = 1 by norm_num,rpow_one]
    at hh

def CellRelative (α : ℝ) (t : ℝ≥0) (q b : ℝ) (j : ℤ) (ω : Slice) : Prop :=
  ∀ x ∈ cell (cellSize t) j, ∀ y : ℤ, |((y : ℝ)-x)/t| ≤ q →
    AccuratePair t x y (α * shapeCost t x y + b) ω

def RelativeLocal (α q : ℝ) : Prop :=
  ∃ C p δ : ℝ, 0 < C ∧ 0 < p ∧ 0 < δ ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ u : ℝ, 1 ≤ u → u ≤ (t : ℝ)^δ →
    (clocks t).real {ω | ¬CellRelative α t q (C * beta t * u^p) 0 ω} ≤ C * exp (-u)

private theorem from_tiles (hα : 0 < α) (hα' : α ≤ 1/2)
    (ht : 0 < t) (hq : q < 1) (hC : 0 < C) (hp : 0 < p)
    (hu : 1 ≤ u) (hD : 0 < D) (hL : 0 < L) (hL' : 2*D + E ≤ L)
    (hc : Consistent ω) (hd : ∀ x, FiniteDepth ω x)
    (hs : CellShape t α D) (hw : AllTiles α t C p u ω)
    (ha : ∀ x y : ℤ, 1/4 ≤ |((y : ℝ)-x)/t| → |((y : ℝ)-x)/t| ≤ 1 →
      (t : ℝ)^(3/4 : ℝ) ≤ shapeCost t x y)
    (he : ∀ {x y j : ℤ}, x ∈ cell (cellSize t) 0 → y ∈ cell (cellSize t) j →
      |((y : ℝ)-x)/t| ≤ 1 → 5*C * beta t * (cellParameter u j)^p ≤
        α * shapeCost t x y + E * beta t * u^p)
    (hg : ConeAccurate t 2 (max q (1/2)) (α*(t : ℝ)^(3/4 : ℝ)) ω) :
    CellRelative (4*α) t q (L * beta t * u^p) 0 ω := by
  intro x hx y hz
  have hz' := hz.trans hq.le
  have hp' := NNReal.coe_pos.mpr ht
  have hu' := zero_lt_one.trans_le hu
  have hb := beta_pos t
  have hx' : |(x : ℝ)| ≤ t := by
    rw [abs_of_nonneg (cellSize_mem hx).1]
    exact (cellSize_mem hx).2.le.trans (spatialWidth_le _)
  rcases le_or_gt (1/4) |((y : ℝ)-x)/t| with hv|hv
  · apply (hg x y (by linarith) (hz.trans (le_max_left _ _))).mono
    have := mul_nonneg (mul_pos hL hb).le (rpow_pos_of_pos hu' p).le
    linarith only [mul_le_mul_of_nonneg_left (ha x y hv hz') hα.le,this,
      mul_nonneg hα.le (shapeCost_nonneg hz')]
  have hy' : |(y : ℝ)| ≤ 2*t := by
    rw [abs_div,abs_of_pos hp',div_le_iff₀ hp'] at hz'
    linarith [abs_sub_abs_le_abs_sub (y : ℝ) x]
  obtain ⟨j,hy⟩ : ∃ j, y ∈ cell (cellSize t) j := ⟨_,mem_cell (cellSize_pos ht) _⟩
  have hwide : Wide α t ω := fun a b h1 h2 => hg a b h1 (h2.trans (le_max_right _ _))
  have huj := hu.trans (cellParameter_ge u j)
  have hh := hw j (startCells_mem ht hy hy')
  apply (hh.accurate hα hα' ht hc hd hwide hx hy hv.le hs hD
    (mul_nonneg (mul_pos hC hb).le (rpow_nonneg (zero_le_one.trans huj) _))).mono
  have h₁ := mul_le_mul_of_nonneg_left (one_le_rpow hu hp.le)
    (show 0 ≤ D * beta t by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hL' (show 0 ≤ beta t * u^p by positivity)
  linarith only [he hx hy hz',h₁,h₂]

/-- The fixed-time local estimate follows from one compact window and fixed-pair tails. -/
theorem relative_local (hw : WindowTail) (hp : RelativePointTail α)
    (hα : 0 < α) (hα' : α ≤ 1/2) (hq : q < 1) : RelativeLocal (4*α) q := by
  obtain ⟨C,p,δ,hC,hp',hδ,h⟩ := all_tiles hw hp
  obtain ⟨D,hD,hs⟩ := hw.cell_shape hα
  obtain ⟨E,hE,he⟩ := tile_absorb (show 0 < 5*C by positivity) hp' hα
  let L := max (2*D+E) (6*C*(∑' j, cellWeightTail j)+30)
  have hL : 0 < L := lt_max_of_lt_left (by positivity)
  have hg := cone_accuracy (by norm_num : (0 : ℝ) ≤ 2) (max_lt hq (by norm_num : (1/2 : ℝ) < 1))
    hα
    (by norm_num : (1/8 : ℝ)+1/2 < 3/4) (by norm_num)
  refine ⟨L,p,min δ (1/8),hL,hp',by positivity,?_⟩
  filter_upwards [h,hs,hw.away,hg,eventually_ge_atTop 1] with t ht hs ha hg ht' u hu hu'
  have ht₁ : (1 : ℝ) ≤ t := by exact_mod_cast ht'
  have ht₀ := zero_lt_one.trans_le ht'
  have h₁ := ht u hu (hu'.trans (rpow_le_rpow_of_exponent_le ht₁ (min_le_left _ _)))
  have h₂ := hg u hu (hu'.trans (rpow_le_rpow_of_exponent_le ht₁ (min_le_right _ _)))
  apply le_trans _ ((measureReal_union_le _ _).trans ((add_le_add h₁ h₂).trans ?_))
  · apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [clocks_consistent t,finite_depth t] with ω hc hd
    intro hbad
    by_contra hh
    apply hbad
    exact from_tiles hα hα' ht₀ hq hC hp' hu hD hL (le_max_left _ _) hc hd hs
      (by_contra fun hn => hh (.inl hn)) ha (fun hx hy hz => he ht₀ hu hx hy hz)
      (by_contra fun hn => hh (.inr hn))
  · rw [← add_mul]
    exact mul_le_mul_of_nonneg_right ((le_of_eq (show
      6*C*(∑' j, cellWeightTail j) + 6*(2*2+1) = 6*C*(∑' j, cellWeightTail j)+30 by ring)).trans
      (le_max_right _ _)) (exp_pos _).le

theorem RelativeLocal.half (h : RelativeLocal (1/2) q) : LocalKernel q := by
  obtain ⟨C,p,δ,hC,hp,hδ,h⟩ := h
  refine ⟨C,p,δ,hC,hp,hδ,?_⟩
  filter_upwards [h] with t ht u hu hu'
  apply le_trans _ (ht u hu hu')
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hn he
  apply hn
  intro x hx y hz
  change AccuratePair t x y (shapeCost t x y/2 + C*beta t*u^p) ω
  exact (he x hx y hz).mono (by linarith)

theorem local_kernel (hw : WindowTail) (hp : PointTail) (hq : q < 1) : LocalKernel q := by
  apply RelativeLocal.half
  rw [show (1/2 : ℝ) = 4*(1/8) by norm_num]
  exact relative_local hw hp (by norm_num) (by norm_num) hq

end
end KPZ.Fields
