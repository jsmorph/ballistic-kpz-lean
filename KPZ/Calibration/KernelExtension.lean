module

public import KPZ.Calibration.LocalKernel

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Calibration

private def startCells (t : ℝ≥0) (R : ℝ) := window 0 ⌊1+R*t⌋₊

private theorem startCells_mem {t : ℝ≥0} (ht : 0 < t) {R : ℝ} {x j : ℤ}
    (hx : x ∈ cell (cellSize t) j) (hx' : |(x : ℝ)| ≤ R*t) : j ∈ startCells t R := by
  have hm := cellSize_pos ht
  have hh := cell_index_bound hm hx one_pos (by exact_mod_cast hm)
  rw [div_one] at hh
  rw [startCells,mem_window,sub_zero]
  apply Nat.le_floor
  rw [cast_abs_int]
  linarith

private theorem cellParameter_limit {a R δ : ℝ} (ha : 0 < a) (hR : 0 < R) (hδ : 0 < δ) :
    ∀ᶠ t : ℝ≥0 in atTop, ∀ u : ℝ, u ≤ (t : ℝ)^min (δ/2) (1/2) →
      u ≤ a*t ∧ ∀ j ∈ startCells t R, cellParameter u j ≤ (t : ℝ)^δ := by
  have ht := NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hd := (tendsto_rpow_atTop hδ).comp ht
  have hd' := (tendsto_rpow_atTop (half_pos hδ)).comp ht
  have hs := tendsto_sqrt_atTop.comp ht
  filter_upwards [eventually_ge_atTop 1,hd.eventually_ge_atTop (8*log (2+R)),
    hd'.eventually_ge_atTop 2,hs.eventually_ge_atTop (1/a),
    ht.eventually ((isLittleO_log_rpow_atTop hδ).def (by norm_num : (0 : ℝ) < 1/8))]
      with t h₁ h₂ h₃ h₄ h₅
  simp only [Function.comp_apply,id_eq] at h₂ h₃ h₄ h₅
  have h : (1 : ℝ) ≤ t := by exact_mod_cast h₁
  have h' := zero_lt_one.trans_le h
  intro u hu
  constructor
  · have hu' := hu.trans (rpow_le_rpow_of_exponent_le h (min_le_right _ _))
    rw [← sqrt_eq_rpow] at hu'
    have hp := (div_le_iff₀ ha).mp h₄
    have he := mul_le_mul_of_nonneg_left hp (sqrt_nonneg t)
    rw [← mul_assoc,mul_self_sqrt h'.le] at he
    linarith
  intro j hj
  have hu' := hu.trans (rpow_le_rpow_of_exponent_le h (min_le_left _ _))
  have he : ((t : ℝ)^(δ/2))^2 = (t : ℝ)^δ := by
    rw [← rpow_two,← rpow_mul h'.le,div_mul_cancel₀ _ (by norm_num)]
  have hu'' : 2*u ≤ (t : ℝ)^δ := by nlinarith
  rw [startCells,mem_window,sub_zero] at hj
  have hj' := (Nat.cast_le (α := ℝ)).mpr hj |>.trans (Nat.floor_le (by positivity))
  rw [cast_abs_int] at hj'
  have hlog := log_le_log (by positivity : 0 < 1 + |(j : ℝ)|)
    (by linarith : 1 + |(j : ℝ)| ≤ (2+R)*t)
  rw [log_mul (by positivity) h'.ne'] at hlog
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (log_nonneg h),
    abs_of_nonneg (rpow_nonneg h'.le _)] at h₅
  unfold cellParameter
  linarith

private def shiftedFailure (t : ℝ≥0) (q R C p u : ℝ) : Set Slice :=
  ⋃ j ∈ startCells t R, {ω | ¬cellAccurate t q (C * beta t * (cellParameter u j)^p) j ω}

private theorem shiftedFailure_bound {t : ℝ≥0} {q R C p δ u : ℝ} (hC : 0 < C) (hu : 1 ≤ u)
    (hb : ∀ j ∈ startCells t R, cellParameter u j ≤ (t : ℝ)^δ)
    (h : ∀ v : ℝ, 1 ≤ v → v ≤ (t : ℝ)^δ →
      (clocks t).real {ω | ¬cellAccurate t q (C * beta t * v^p) 0 ω} ≤ C * exp (-v)) :
    (clocks t).real (shiftedFailure t q R C p u) ≤ C * (∑' j, cellWeightTail j) * exp (-u) := by
  apply le_trans (measureReal_biUnion_finset_le _ _)
  calc
    _ ≤ ∑ j ∈ startCells t R, C * exp (-u) * cellWeightTail j := by
      apply Finset.sum_le_sum
      intro j hj
      rw [mul_assoc C (exp (-u)),← cellParameter_exp]
      exact (cellAccurate_failure_le _ _ _ _).trans
        (h _ (hu.trans (cellParameter_ge _ _)) (hb j hj))
    _ = C * exp (-u) * ∑ j ∈ startCells t R, cellWeightTail j := by rw [Finset.mul_sum]
    _ ≤ _ := by
      rw [mul_right_comm C (∑' j, cellWeightTail j)]
      exact mul_le_mul_of_nonneg_left (cellWeightTail_summable.sum_le_tsum _
        (fun _ _ => cellWeightTail_nonneg _)) (by positivity)

private theorem cellParameter_error {t : ℝ≥0} (ht : 0 < t) {x j : ℤ}
    (hx : x ∈ cell (cellSize t) j) {C p u : ℝ} (hC : 0 < C) (hp : 0 < p) (hu : 1 ≤ u) :
    C * beta t * (cellParameter u j)^p ≤
      (C*2^p) * beta t * (u + log (2 + |(x : ℝ)| / spatialWidth t))^p := by
  have hh := cell_index_bound (cellSize_pos ht) hx (spatialWidth_pos ht) (Nat.le_ceil _)
  have hlog := log_le_log (by positivity : 0 < 1 + |(j : ℝ)|)
    (by linarith : 1 + |(j : ℝ)| ≤ 2 + |(x : ℝ)| / spatialWidth t)
  have h₁ := zero_lt_one.trans_le (hu.trans (cellParameter_ge u j))
  have h₂ : cellParameter u j ≤ 2*(u + log (2 + |(x : ℝ)| / spatialWidth t)) := by
    unfold cellParameter
    linarith
  apply le_trans (mul_le_mul_of_nonneg_left (rpow_le_rpow h₁.le h₂ hp.le)
    (mul_nonneg hC.le (beta_pos _).le))
  rw [mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by linarith)]
  exact le_of_eq (by ring)

end Calibration

open Calibration

private theorem kernel_extension {t : ℝ≥0} (ht : 0 < t) {q R c C D p u : ℝ}
    (hC : 0 < C) (hp : 0 < p) (hu : 1 ≤ u) (hD : C * 2^p ≤ D) :
    {ω | ¬KernelBounds t R q c D p u ω} ⊆
      shiftedFailure t q R C p u ∪ farFailure t R q c := by
  intro ω hω
  by_contra h
  apply hω
  intro x y hx _
  constructor
  · intro hz
    obtain ⟨j,hj⟩ : ∃ j, x ∈ cell (cellSize t) j := ⟨_,mem_cell (cellSize_pos ht) x⟩
    have ha : cellAccurate t q (C*beta t*(cellParameter u j)^p) j ω :=
      by_contra fun he => h (.inl (Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr
        ⟨startCells_mem ht hj hx,he⟩⟩))
    obtain ⟨k,hk,hk'⟩ := ha x hj y hz
    have h₁ : 1 ≤ 2 + |(x : ℝ)|/spatialWidth t :=
      by linarith [div_nonneg (abs_nonneg (x : ℝ)) (spatialWidth_pos ht).le]
    have h₂ := add_nonneg (zero_le_one.trans hu) (log_nonneg h₁)
    refine ⟨k,hk,hk'.trans (add_le_add le_rfl ((cellParameter_error ht hj hC hp hu).trans ?_))⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD (beta_pos _).le)
      (rpow_nonneg h₂ _)
  · intro hz k hk
    exact le_of_not_gt fun he => h (.inr ⟨x,y,k,hx,hz,hk,he⟩)

theorem LocalKernel.estimates {q : ℝ} (h : LocalKernel q) (hq : 0 < q) (hq' : q < 1)
    (hgap : 2.94 < speed + q) : KernelEstimates := by
  intro R hR
  obtain ⟨C,p,δ,hC,hp,hδ,hk⟩ := h
  let c := (speed + q - 2.94)/2
  let D := max (C * 2^p) (C * (∑' j, cellWeightTail j) + 1)
  have hc : 0 < c := half_pos (sub_pos.mpr hgap)
  obtain ⟨a,ha,hf⟩ := far_direction hR (by unfold c; linarith : 2.94 + c ≤ speed + q)
  refine ⟨q,c,D,p,min (δ/2) (1/2),hq,hq',hc,by unfold D; positivity,hp,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0,hk,hf,cellParameter_limit ha hR hδ] with t ht hK hF hL
  intro u hu hu'
  obtain ⟨h₁,h₂⟩ := hL u hu'
  have h₃ := shiftedFailure_bound hC hu h₂ hK
  have h₄ := hF.trans (exp_monotone (by linarith : -a*t ≤ -u))
  apply le_trans (measureReal_mono (kernel_extension ht hC hp hu (le_max_left _ _)))
  apply le_trans ((measureReal_union_le _ _).trans (add_le_add h₃ h₄))
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le)
  rw [add_mul,one_mul]

theorem LocalKernel.estimates_of_fixed (h : LocalKernel 0.99) : KernelEstimates :=
  h.estimates (by norm_num) (by norm_num) (by linarith [speed_lower_ten])

end
end KPZ
