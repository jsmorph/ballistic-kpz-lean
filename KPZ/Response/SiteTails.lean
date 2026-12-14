module

public import KPZ.Response.SiteCosts

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Calibration

theorem path_length_tail (t : ℝ≥0) (x : ℤ) (a : ℝ) :
    (clocks t).real {ω | ∃ B w, Path (ω B) x w ∧ a < (w.length:ℝ)} ≤
      exp (9*t-a) := by
  have h : 3 * exp 1 ≤ 9 := by
    have hh := exp_bound' zero_le_one (le_refl 1) (show 0 < 2 by decide)
    norm_num [Finset.sum_range_succ,Nat.factorial] at hh
    linarith
  apply le_trans _ ((ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((word_bound t x ⌈a⌉₊).trans (min_le_right _ _))).trans ?_)
  · refine measureReal_mono ?_
    rintro ω ⟨B,w,hp,ha⟩
    exact ⟨B,w,hp,Nat.ceil_le.mpr ha.le⟩
  rw [ENNReal.toReal_ofReal (exp_pos _).le,exp_le_exp]
  exact sub_le_sub (mul_le_mul_of_nonneg_right h t.coe_nonneg) (Nat.le_ceil _)

theorem longCell_tail {t : ℝ≥0} (ht : 0 < t) {a : ℝ} (ha : 20*t ≤ a) :
    (clocks t).real (LongCell t a) ≤ exp (-(1/2)*a) := by
  have hw : (cellSize t : ℝ) ≤ exp t :=
    (Nat.ceil_lt_add_one (spatialWidth_pos ht).le).le.trans
      ((add_le_add_left (spatialWidth_le t) _).trans (add_one_le_exp _))
  apply le_trans (measureReal_biUnion_finset_le _ _)
  apply le_trans (Finset.sum_le_sum (fun x _ => path_length_tail t x a))
  rw [Finset.sum_const,nsmul_eq_mul,cell,Int.card_Ico]
  simp only [zero_mul,zero_add,sub_zero,Int.toNat_natCast]
  apply le_trans (mul_le_mul_of_nonneg_right hw (exp_pos _).le)
  rw [← exp_add,exp_le_exp]
  linarith

theorem polynomial_tail {r a : ℝ} (hr : 0 < r) (ha : 0 < a) (m : ℕ) :
    ∀ᶠ u : ℝ in atTop, exp (-a*u^r) ≤ 1/u^m := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (m/r) a ha).comp
    (tendsto_rpow_atTop hr)
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one),eventually_gt_atTop 0] with u hn hu
  change (u^r)^(m/r) * exp (-a*u^r) < 1 at hn
  rw [← rpow_mul hu.le,show r*(m/r) = (m:ℝ) by field_simp,rpow_natCast] at hn
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact hn.le

private theorem kernel_error {C p r : ℝ} (hC : 0 < C) (hp : 0 < p) (hr : 0 < r)
    (hr' : r*p < 1) :
    ∀ᶠ u : ℝ in atTop, 1 + C*(u^r+log 3)^p ≤ u := by
  have ht := tendsto_rpow_atTop (sub_pos.mpr hr')
  filter_upwards [(tendsto_rpow_atTop hr).eventually_ge_atTop (log 3),
    ht.eventually_ge_atTop (1+C*2^p),eventually_ge_atTop 1] with u hu hv hw
  have hu' := zero_lt_one.trans_le hw
  have hx := one_le_rpow hw (mul_pos hr hp).le
  rw [rpow_sub hu',rpow_one,le_div_iff₀ (by positivity)] at hv
  apply le_trans _ hv
  have ha : 0 ≤ log 3 := log_nonneg (by norm_num)
  calc
    _ ≤ 1 + C*(2*u^r)^p := by gcongr; linarith
    _ ≤ _ := by
      rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity),← rpow_mul hu'.le]
      linarith

/-- The cost of travelling one spatial width, with polynomial tails of every order.
The same event includes the lower bound for the return score. -/
theorem site_cost_tails (h : KernelEstimates) :
    ∃ c : ℝ, 0 < c ∧ 9*c ≤ 1 ∧ ∀ m : ℕ, ∃ A : ℝ, 0 < A ∧
      ∀ᶠ t : ℝ≥0 in atTop, ∀ u : ℝ, 0 < u → ∀ j : ℤ,
        (clocks t).real {ω | ¬GoodCell t c u j ω} ≤ A/u^m := by
  obtain ⟨q,b,C,p,δ,hq,hq',hb,hC,hp,hδ,hk⟩ := h 21 (by norm_num)
  let c := min (1/9) (b/180)
  have hc : 0 < c := by unfold c; positivity
  have hc₁ : 9*c ≤ 1 := by linarith [show c ≤ 1/9 from min_le_left _ _]
  have hc₂ : 180*c ≤ b := by linarith [show c ≤ b/180 from min_le_right _ _]
  let r := min (δ/2) (min (1/4) (1/(2*p)))
  have hr : 0 < r := by unfold r; positivity
  have hrδ : r < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hr' : r < 1/2 := (le_trans (min_le_right _ _) (min_le_left _ _)).trans_lt
    (by norm_num : (1:ℝ)/4 < 1/2)
  have hrp : r*p < 1 := by
    have h₁ : r ≤ 1/(2*p) := (min_le_right _ _).trans (min_le_right _ _)
    linarith [(le_div_iff₀ (by positivity)).mp h₁]
  refine ⟨c,hc,hc₁,?_⟩
  intro m
  obtain ⟨U,hU⟩ := eventually_atTop.mp
    ((eventually_ge_atTop 1).and ((kernel_error hC hp hr hrp).and
      (polynomial_tail hr (by norm_num : (0:ℝ) < 1/2) m)))
  have hU₁ := (hU U le_rfl).1
  have hU₀ := zero_lt_one.trans_le hU₁
  refine ⟨U^m+1+C,by positivity,?_⟩
  filter_upwards [hk,eventually_ge_atTop 1,kernel_scale (by norm_num : (0:ℝ) < 20)
    (by norm_num : (0:ℝ) < 1) hr hrδ hr'] with t ht ht₁ ht₂
  intro u hu j
  rcases le_total u U with hus|hus
  · apply measureReal_le_one.trans
    rw [one_le_div (by positivity)]
    linarith [pow_le_pow_left₀ hu.le hus m]
  obtain ⟨hu₁,he,hp'⟩ := hU u hus
  have hv := one_le_rpow hu₁ hr.le
  have ht₀ := zero_lt_one.trans_le ht₁
  apply (goodCell_failure_le t c u j).trans
  rcases le_total u (20*t) with hu'|hu'
  · obtain ⟨hvδ,hvt,_⟩ := ht₂ u hu.le hu'
    have hs : {ω | ¬GoodCell t c u 0 ω} ⊆ LongCell t (20*t) ∪
        {ω | ¬KernelBounds t 21 q b C p (u^r) ω} := by
      intro ω hn
      by_cases hl : ω ∈ LongCell t (20*t)
      · exact Or.inl hl
      exact Or.inr fun hω => hn (GoodCell.of_kernel ht₁ hc.le (by linarith)
        hc₂ hq hq' hC hp hv he hl hω)
    apply (measureReal_mono hs).trans
    apply (measureReal_union_le _ _).trans
    have hh := longCell_tail ht₀ (le_refl (20*(t:ℝ)))
    have hl := hh.trans ((exp_le_exp.mpr (by linarith)).trans hp')
    have hk' := (ht _ hv hvδ).trans (mul_le_mul_of_nonneg_left
      ((exp_le_exp.mpr (by linarith)).trans hp') hC.le)
    apply (add_le_add hl hk').trans
    rw [← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hU₀.le m]) (by positivity)
  · have hs : {ω | ¬GoodCell t c u 0 ω} ⊆ LongCell t u :=
      fun _ hn => by_contra fun hl => hn (GoodCell.of_length ht₁ hc.le hc₁ hu' hl)
    have h₁ := rpow_le_self_of_one_le hu₁ (by linarith : r ≤ 1)
    apply (measureReal_mono hs).trans
    apply ((longCell_tail ht₀ hu').trans ((exp_le_exp.mpr (by linarith)).trans hp')).trans
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hU₀.le m]) (by positivity)

def GoodWindow (t : ℝ≥0) (c u : ℝ) (R : ℕ) (ω : Slice) : Prop :=
  ∀ x ∈ window 0 R, GoodSite t c u x ω

theorem goodWindow_measurable (t : ℝ≥0) (c u : ℝ) (R : ℕ) :
    MeasurableSet {ω | GoodWindow t c u R ω} := by
  simp only [GoodWindow,Set.ofPred_forall]
  exact MeasurableSet.iInter fun x => MeasurableSet.iInter fun _ => goodSite_measurable _ _ _ x

theorem goodWindow_failure {t : ℝ≥0} {c u a : ℝ} (ht : 0 < t) (ha : 0 ≤ a)
    (h : ∀ j : ℤ, (clocks t).real {ω | ¬GoodCell t c u j ω} ≤ a) (R : ℕ) :
    (clocks t).real {ω | ¬GoodWindow t c u R ω} ≤ 3 * (1 + R/spatialWidth t) * a := by
  let J := 1 + R/spatialWidth t
  have hw := spatialWidth_pos ht
  have hj : 1 ≤ J := le_add_of_nonneg_right (by positivity)
  have he : {ω | ¬GoodWindow t c u R ω} ⊆
      ⋃ j ∈ window 0 ⌊J⌋₊, {ω | ¬GoodCell t c u j ω} := by
    intro ω hn
    obtain ⟨x,hx,hx'⟩ := not_forall₂.mp hn
    have hm := cellSize_pos ht
    have hd := mem_cell hm x
    have hs := cell_index_bound hm hd hw (Nat.le_ceil _)
    have hx₁ : |(x:ℝ)| ≤ R := by
      rw [← cast_abs_int,Nat.cast_le]
      simpa [mem_window] using hx
    have h₁ : x / (cellSize t : ℤ) ∈ window 0 ⌊J⌋₊ := by
      rw [mem_window,sub_zero]
      apply Nat.le_floor
      rw [cast_abs_int]
      exact hs.trans (add_le_add_right (div_le_div_of_nonneg_right hx₁ hw.le) _)
    exact Set.mem_iUnion.mpr ⟨_,Set.mem_iUnion.mpr ⟨h₁,fun hg => hx' (hg x hd)⟩⟩
  apply (measureReal_mono he (measure_ne_top _ _)).trans
  apply (measureReal_biUnion_finset_le _ _).trans
  apply (Finset.sum_le_sum (fun j _ => h j)).trans
  rw [Finset.sum_const,nsmul_eq_mul,window_card]
  push_cast
  apply mul_le_mul_of_nonneg_right _ ha
  change _ ≤ 3*J
  linarith [Nat.floor_le (zero_le_one.trans hj)]

theorem GoodSite.path {t : ℝ≥0} {c u : ℝ} {x : ℤ} {ω : Slice}
    (h : GoodSite t c u x ω) (hd : FiniteDepth ω x)
    {B : Box} {w : List Move} (hw : Path (ω B) x w) :
    score w + costSlope t c * |(endpoint x w:ℝ)-x| ≤ speed*t + u*beta t := by
  let y := endpoint x w
  have he : (fromSite x (y-x) (score w)).arrived ω := by
    refine ⟨B,w,hw,?_,le_rfl⟩
    unfold y
    rw [endpoint_disp]
    ring
  have hr := (fromSite_score hd).mp he
  cases hq : passageScore x y ω using WithBot.recBotCoe with
  | bot =>
    rw [hq] at hr
    exact (WithBot.not_coe_le_bot _ hr).elim
  | coe k =>
    rw [hq] at hr
    exact (add_le_add_left (Nat.cast_le.mpr (WithBot.coe_le_coe.mp hr)) _).trans (h.1 y k hq)

end Response

end
end KPZ
