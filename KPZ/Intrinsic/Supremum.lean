module

public import KPZ.Intrinsic.Holder

@[expose] public section

namespace KPZ.Intrinsic

open MeasureTheory Filter Set Topology Interpolation Intervals Fields Calibration
open KPZDirectedLandscape KPZDirectedLandscape.FieldProbability
open scoped ENNReal NNReal
noncomputable section

variable {W A : ℕ → ℝ} {p α C : ℝ} {K : Set R4up} {n : ℕ}

variable {b : ℝ≥0}

def supPower (K : Set R4up) (p : ℝ) (f : Passage) : ℝ≥0∞ :=
  ⨆ x : K, ENNReal.ofReal (|f x|^p)

theorem supPower_norm [CompactSpace K] (f : Passage) (hp : 0 < p) :
    supPower K p f = ENNReal.ofReal (‖f.restrict K‖^p) := by
  apply le_antisymm
  · apply iSup_le
    intro x
    apply ENNReal.ofReal_le_ofReal
    apply Real.rpow_le_rpow (abs_nonneg _) _ hp.le
    exact (Real.norm_eq_abs _).ge.trans ((f.restrict K).norm_coe_le_norm x)
  rcases isEmpty_or_nonempty K with h|h
  · have he : f.restrict K = 0 := by ext x; exact isEmptyElim x
    rw [he,norm_zero,Real.zero_rpow hp.ne',ENNReal.ofReal_zero]
    exact zero_le
  obtain ⟨o,_,ho⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty : (univ : Set K).Nonempty)
    (f.restrict K).continuous.norm.continuousOn
  have hl := ((f.restrict K).norm_le (norm_nonneg (f.restrict K o))).mpr
    (fun x => ho (mem_univ x))
  apply le_iSup_of_le o
  apply ENNReal.ofReal_le_ofReal
  exact Real.rpow_le_rpow (norm_nonneg _) (hl.trans_eq (Real.norm_eq_abs _)) hp.le

theorem pair_power (x y : ℝ) (hp : 0 < p) :
    ENNReal.ofReal (|x|^p) ≤ ENNReal.ofReal (2^p) *
      (ENNReal.ofReal (|y|^p) + ENNReal.ofReal (dist x y^p)) := by
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have he : |x| ≤ 2*max |y| (dist x y) := by
    rw [Real.dist_eq]
    linarith only [abs_sub_abs_le_abs_sub x y,le_max_left |y| |x-y|,le_max_right |y| |x-y|]
  apply (Real.rpow_le_rpow (abs_nonneg _) he hp.le).trans
  rw [Real.mul_rpow (by norm_num) (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total |y| (dist x y) with h|h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left (by positivity)
  rw [max_eq_left h]
  exact le_add_of_nonneg_right (by positivity)

theorem supPower_holder (hk : IsCompact K) (o : K) (hp : 0 < p)
    (hb : 0 < b) (f : Passage) :
    supPower K p f ≤ ENNReal.ofReal (2^p) * (ENNReal.ofReal (|f o|^p) +
      ENNReal.ofReal ((Metric.diam K)^((b:ℝ)*p)) *
        holderSeminormPow p.toNNReal b (f.restrict K)) := by
  apply iSup_le
  intro x
  apply (pair_power _ (f o) hp).trans
  apply mul_le_mul_right
  apply add_le_add_right
  have hd : dist x o ≤ Metric.diam K := by
    change dist x.val o.val ≤ _
    exact Metric.dist_le_diam_of_mem hk.isBounded x.property o.property
  have h := increment_power (f.restrict K) x o p.toNNReal b
    (Real.toNNReal_pos.mpr hp) hb hd
  rwa [Real.coe_toNNReal _ hp.le] at h

theorem GridMoments.sup_moment (h : GridMoments W A p α)
    (hp : 1 ≤ p) (hα : 0 < α) (hα' : α ≤ 1) (hq : 4 < α*p)
    (hk : IsCompact K) (hne : K.Nonempty) :
    ∃ L : ℝ≥0∞, L ≠ ∞ ∧ ∀ᶠ n in atTop,
      (∫⁻ f, supPower K p f ∂(law n (W n) (A n) : Measure Passage)) ≤ L := by
  have hp' := zero_lt_one.trans_le hp
  obtain ⟨t,ht,ht'⟩ := exists_between (div_pos (sub_pos.mpr hq) hp')
  let b : ℝ≥0 := ⟨t,ht.le⟩
  obtain ⟨M,hM⟩ := h.holder (b := b) hp hα hα' hq ⟨ht,ht'⟩ hk hne
  obtain ⟨B,hB⟩ := h.local_bounds hp hα hα' hk hne
  let o : K := ⟨hne.choose,hne.choose_spec⟩
  let d := ENNReal.ofReal ((Metric.diam K)^((b:ℝ)*p))
  have hm : Measurable (fun f : Passage => ENNReal.ofReal (|f o|^p)) :=
    ((continuous_abs.measurable.comp (ContinuousMap.measurable_eval _)).pow_const p).ennreal_ofReal
  refine ⟨ENNReal.ofReal (2^p) * (B+d*M),by unfold d; finiteness,?_⟩
  filter_upwards [hB,hM] with n hn hl
  apply (lintegral_mono (supPower_holder hk o hp' (show 0 < b from ht))).trans
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left hm,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right (add_le_add (hn.1 o) (mul_le_mul_right hl _)) _

end
end KPZ.Intrinsic
