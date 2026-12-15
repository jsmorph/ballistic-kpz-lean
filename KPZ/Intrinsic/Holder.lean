module

public import KPZ.Intrinsic.Moments

@[expose] public section

namespace KPZ.Intrinsic

open MeasureTheory Filter Set Topology Interpolation Intervals Fields Calibration
open KPZDirectedLandscape KPZDirectedLandscape.FieldProbability
open scoped ENNReal NNReal
noncomputable section

variable {W A : ℕ → ℝ} {p α C : ℝ} {K : Set R4up} {n : ℕ}

variable {b : ℝ≥0}

theorem compact_cover (hk : IsCompact K) :
    ∃ D : ℝ, 0 < D ∧ ∀ r : ℝ≥0, 0 < r → (r:ℝ) ≤ Metric.diam (univ : Set K) →
      ∃ s : Finset K, (s.card:ℝ) ≤ D * (r:ℝ)^(-(4:ℝ)) ∧ ∀ x : K, ∃ y ∈ s, dist x y ≤ r := by
  obtain ⟨L,hl⟩ := hk.exists_bound_of_continuousOn coordinates.continuous.continuousOn
  let e (x : K) := fourCoordinates x.val.val
  have he : Isometry e := coordinates.comp isometry_subtype_coe
  let R := max 1 L
  have hr : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have hb (x : K) (i : Fin 4) : |e x i| ≤ R := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (e x) i).trans ((hl _ x.property).trans (le_max_right _ _))
  refine ⟨(4*R)^4,by positivity,?_⟩
  simpa only [Nat.cast_ofNat] using exists_finset_cover_of_isometry_pi e he R hr hb

theorem GridMoments.holder (h : GridMoments W A p α)
    (hp : 1 ≤ p) (hα : 0 < α) (hα' : α ≤ 1) (hq : 4 < α*p)
    (hb : (b:ℝ) ∈ Ioo 0 ((α*p-4)/p)) (hk : IsCompact K) (hne : K.Nonempty) :
    ∃ L : ℝ≥0, ∀ᶠ n in atTop,
      (∫⁻ f, holderSeminormPow p.toNNReal b (f.restrict K)
        ∂(law n (W n) (A n) : Measure Passage)) ≤ L := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk
  obtain ⟨D,hD,hc⟩ := compact_cover hk
  have hp' := zero_lt_one.trans_le hp
  have he := Real.coe_toNNReal p hp'.le
  obtain ⟨R,hr⟩ := exists_holderSeminormPow_moment_le D 4 p.toNNReal (α*p) b
    hD (by norm_num) (Real.toNNReal_pos.mpr hp') hq (by rwa [he])
  obtain ⟨B,hB⟩ := h.local_bounds hp hα hα' hk hne
  refine ⟨B*R (Metric.diam (univ : Set K)),?_⟩
  filter_upwards [hB] with n hn
  let ν := law n (W n) (A n)
  let g (f : Passage) := f.restrict K
  have hg : Measurable g := (ContinuousMap.continuous_restrict K).measurable
  have hinc (x y : K) :
      (∫⁻ f, ENNReal.ofReal (dist (f x) (f y)^(p.toNNReal:ℝ))
        ∂(ν.map g : Measure C(K,ℝ))) ≤ ENNReal.ofReal ((B:ℝ)*dist x y^(α*p)) := by
    rw [he,ProbabilityMeasure.toMeasure_map,lintegral_map (by fun_prop) hg]
    exact hn.2 x y
  have ht := hr K hc B (ν.map g) hinc
  rw [ProbabilityMeasure.toMeasure_map,lintegral_map (measurable_holderSeminormPow _ _) hg,
    ← ENNReal.coe_mul] at ht
  exact ht

theorem increment_power {S : Type*} [MetricSpace S] (f : C(S,ℝ))
    (x y : S) (p b : ℝ≥0) (hp : 0 < p) (hb : 0 < b) {L : ℝ} (h : dist x y ≤ L) :
    ENNReal.ofReal (dist (f x) (f y)^(p:ℝ)) ≤
      ENNReal.ofReal (L ^ ((b:ℝ)*p))*holderSeminormPow p b f := by
  have hp' := NNReal.coe_pos.mpr hp
  by_cases he : x = y
  · rw [he,dist_self,Real.zero_rpow hp'.ne',ENNReal.ofReal_zero]
    exact zero_le
  have hd := dist_pos.mpr he
  have ht : ENNReal.ofReal (dist (f x) (f y)^(p:ℝ) / dist x y^((b:ℝ)*p)) ≤
      holderSeminormPow p b f :=
    le_iSup_of_le x (le_iSup_of_le y (le_iSup_of_le he le_rfl))
  have hw := ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow hd.le h (mul_pos (NNReal.coe_pos.mpr hb) hp').le)
  apply le_trans _ (mul_le_mul' hw ht)
  rw [← ENNReal.ofReal_mul (by positivity),mul_div_cancel₀ _ (by positivity)]

end
end KPZ.Intrinsic
