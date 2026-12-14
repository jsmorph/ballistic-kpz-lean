module

public import KPZ.Calibration.KernelScale
public import KPZ.Calibration.FinitePressure

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Calibration

private def depthRate := 3*exp 1 + 1

private def kernelRadius := 2*(depthRate+1)

private theorem depthRate_pos : 0 < depthRate := by unfold depthRate; positivity

private theorem kernelRadius_ge : 1 ≤ kernelRadius := by
  unfold kernelRadius
  linarith [depthRate_pos]

private def longPaths (n t : ℝ≥0) (u : ℝ) : Set Slice :=
  ⋃ x ∈ cell (cellSize n) 0, {ω | ∃ B w, Path (ω B) x w ∧ ⌈depthRate*t + u⌉₊ ≤ w.length}

private theorem longPaths_bound {n t : ℝ≥0} (hn : 0 < n) (ht : n ≤ t) (u : ℝ) :
    (clocks t).real (longPaths n t u) ≤ exp (-u) := by
  let d := ⌈depthRate*t + u⌉₊
  have h₁ (x : ℤ) :
      (clocks t).real {ω | ∃ B w, Path (ω B) x w ∧ d ≤ w.length} ≤ exp (-t-u) := by
    apply le_trans (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((word_bound t x d).trans (min_le_right _ _)))
    rw [ENNReal.toReal_ofReal (exp_pos _).le,exp_le_exp]
    have h₂ : depthRate*t + u ≤ d := Nat.le_ceil _
    unfold depthRate at h₂
    linarith
  have hw : (cellSize n : ℝ) ≤ exp t :=
    (Nat.ceil_lt_add_one (spatialWidth_pos hn).le).le.trans
      ((add_le_add_left ((spatialWidth_le n).trans (NNReal.coe_le_coe.mpr ht)) _).trans (add_one_le_exp _))
  apply le_trans (measureReal_biUnion_finset_le _ _)
  apply le_trans (Finset.sum_le_sum (fun x _ => h₁ x))
  rw [Finset.sum_const,nsmul_eq_mul,cell,Int.card_Ico]
  simp only [zero_mul,zero_add,sub_zero,Int.toNat_natCast]
  apply le_trans (mul_le_mul_of_nonneg_right hw (exp_pos _).le)
  rw [← exp_add]
  apply exp_monotone
  linarith

private theorem displacement_lt {n t : ℝ≥0} {u : ℝ} {ω : Slice}
    (h : ω ∉ longPaths n t u) {x y : ℤ} (hx : x ∈ cell (cellSize n) 0)
    {k : ℕ} (hk : passageScore x y ω = ↑k) : |(y : ℝ)-x| < depthRate*t + u := by
  obtain ⟨B,w,hw,he,_⟩ := score_has_path hk
  have hd : w.length < ⌈depthRate*t + u⌉₊ := lt_of_not_ge fun hl =>
    h (Set.mem_iUnion.mpr ⟨x,Set.mem_iUnion.mpr ⟨hx,B,w,hw,hl⟩⟩)
  apply lt_of_le_of_lt _ (Nat.lt_ceil.mp hd)
  rw [← he,← Int.cast_sub,← cast_abs_int]
  exact Nat.cast_le.mpr ((Nat.le_add_right _ _).trans (decision_bound _ _))

def cheapConnection (n N : ℝ≥0) (j : ℤ) (u : ℝ) : Set Slice :=
  {ω | ∃ (x y : ℤ) (k : ℕ), x ∈ cell (cellSize n) 0 ∧ y ∈ cell (cellSize n) j ∧
    passageScore x y ω = ↑k ∧ (speed * (N*n : ℝ≥0) - (k : ℝ)) / beta n < u}

theorem cheapConnection_measurable (n N : ℝ≥0) (j : ℤ) (u : ℝ) :
    MeasurableSet (cheapConnection n N j u) := by
  simp only [cheapConnection,Set.ofPred_exists]
  exact MeasurableSet.iUnion fun x => MeasurableSet.iUnion fun y =>
    MeasurableSet.iUnion fun k => (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      ((passageScore_measurable x y k).inter (MeasurableSet.const _)))

private theorem cheapConnection_bound {n N : ℝ≥0} (hn : 1 ≤ n) (hN : 1 ≤ N)
    {j : ℤ} {q c C p u : ℝ} (hq : q < 1) (hC : 0 < C) (hp : 0 < p) (hu : 1 ≤ u)
    (hj : 4*u ≤ |(j : ℝ)|) (hu' : 2*N*(u+C*(4*u)^p) ≤ |(j : ℝ)| - 1)
    (hb : |(j : ℝ)| ≤ kernelRadius*(N*n : ℝ≥0) →
      u ≤ (N*n : ℝ≥0) ∧ u * beta (N*n) ≤ c*(N*n : ℝ≥0) ∧
      (clocks (N*n)).real {ω | ¬KernelBounds (N*n) kernelRadius q c C p u ω} ≤ C * exp (-u)) :
    (clocks (N*n)).real (cheapConnection n N j u) ≤ (1+C)*exp (-u) := by
  let t := N*n
  have hn' := zero_lt_one.trans_le hn
  have hnt := le_mul_of_one_le_left hn'.le hN
  have ht : (1 : ℝ) ≤ t := by exact_mod_cast hn.trans hnt
  have hL := longPaths_bound hn' hnt u
  have hu₀ := zero_lt_one.trans_le hu
  have ha : N * (2*(u+C*(4*u)^p)) ≤ |(j : ℝ)| - 1 := by linarith
  have ha' : 0 ≤ 2*(u+C*(4*u)^p) := by positivity
  rw [add_mul,one_mul]
  by_cases h : |(j : ℝ)| ≤ kernelRadius*t
  · obtain ⟨h₁,h₂,h₃⟩ := hb h
    refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans (add_le_add hL h₃))
    rintro ω ⟨x,y,k,hx,hy,hk,he⟩
    apply or_iff_not_imp_left.mpr
    intro hω hK
    have hd := displacement_lt hω hx hk
    have hx' := cellSize_mem hx
    have hxt : |(x : ℝ)| ≤ t := by
      rw [abs_of_nonneg hx'.1]
      exact hx'.2.le.trans ((spatialWidth_le n).trans (NNReal.coe_le_coe.mpr hnt))
    have hyt : |(y : ℝ)| ≤ kernelRadius*t := by
      unfold kernelRadius
      change u ≤ (t : ℝ) at h₁
      linarith [abs_sub_abs_le_abs_sub (y : ℝ) x,mul_nonneg depthRate_pos.le t.coe_nonneg]
    exact he.not_ge (kernel_distant_cost hn' hN kernelRadius_ge hq hC hp hu h₂ hK hx hyt
      (cell_separation hn' hN hx hy ha' ha).2 hk)
  · refine le_trans (measureReal_mono ?_) (hL.trans (le_add_of_nonneg_right (by positivity)))
    rintro ω ⟨x,y,k,hx,hy,hk,_⟩
    by_contra hω
    have hd := displacement_lt hω hx hk
    have he := (cell_separation hn' hN hx hy ha' ha).1
    apply h
    unfold kernelRadius
    linarith [mul_nonneg depthRate_pos.le t.coe_nonneg]

end Calibration

open Calibration

theorem KernelEstimates.cheap_tail (h : KernelEstimates) :
    ∃ r D : ℝ, 0 < r ∧ 1 ≤ D ∧ ∀ᶠ n in atTop, ∀ N : ℝ≥0, 1 ≤ N →
      ∀ j : ℤ, 4*D*(N+1) < |(j : ℝ)|^r →
        (clocks (N*n)).real (cheapConnection n N j (|(j : ℝ)|^r)) ≤ D * exp (-|(j : ℝ)|^r) := by
  have hR := zero_lt_one.trans_le kernelRadius_ge
  obtain ⟨q,c,C,p,δ,_,hq,hc,hC,hp,hδ,hk⟩ := h kernelRadius hR
  let r := min (min (δ/2) (1/4)) (1/(p+3))
  have hr : 0 < r := by unfold r; positivity
  have hrδ : r < δ :=
    (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ))
  have hr' : r < 1/2 :=
    (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (by norm_num : (1:ℝ)/4 < 1/2))
  have hrp : r * (p+3) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let D := max (1+C) (1+C*4^p)
  have hD : 1+C ≤ D := le_max_left _ _
  have hD' : 1 ≤ D := (le_add_of_nonneg_right hC.le).trans hD
  refine ⟨r,D,hr,hD',?_⟩
  obtain ⟨n₀,h₀⟩ := eventually_atTop.mp (hk.and (kernel_scale hR hc hr hrδ hr'))
  filter_upwards [eventually_ge_atTop n₀,eventually_ge_atTop 1] with n hn₀ hn
  intro N hN j hj
  have ht := hn₀.trans (le_mul_of_one_le_left (zero_le_one.trans hn) hN)
  obtain ⟨hK,hscale⟩ := h₀ _ ht
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨hu,h₁,h₂⟩ := cell_power_bounds hC hp hr hrp
    (le_max_right _ _) hN' (abs_nonneg (j : ℝ)) hj
  apply le_trans _ (mul_le_mul_of_nonneg_right hD (exp_pos _).le)
  apply cheapConnection_bound hn hN hq hC hp hu h₁ h₂
  intro h'
  obtain ⟨ha,hb,hc'⟩ := hscale _ (abs_nonneg _) h'
  exact ⟨hb,hc',hK _ hu ha⟩

theorem KernelEstimates.distant (h : KernelEstimates) {z : ℝ} (hz : 0 < z) :
    ∃ r : ℝ, 0 < r ∧ DistantCells cellSize z r := by
  obtain ⟨r,D,hr,hD,h'⟩ := h.cheap_tail
  refine ⟨r,hr,min (1/2) z,D,by positivity,hD,?_⟩
  filter_upwards [h'] with n hn
  intro hm N hN j hj
  let u := |(j : ℝ)|^r
  have hu : 0 ≤ u := by unfold u; positivity
  refine cell_bound_outside hm (zero_le_one.trans hD) hz.le ?_ ?_
    (cheapConnection_measurable _ _ _ _) (hn N hN j hj) ?_
  · linarith [mul_le_mul_of_nonneg_right (min_le_left (1/2) z) hu]
  · exact mul_le_mul_of_nonneg_right (min_le_right _ _) hu
  · intro ω x y k hω hx hy hk
    exact le_of_not_gt fun he => hω ⟨x,y,k,hx,hy,hk,he⟩

theorem KernelEstimates.finite_pressure (h : KernelEstimates) (hg : BetaGrowth) : FinitePressure :=
  finite_pressure_rpow hg h.crossing fun _ hz => h.distant hz

end
end KPZ
