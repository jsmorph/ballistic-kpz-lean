module

public import KPZ.Fields.Annuli

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Equilibrium Intervals Real

variable {ρ : ProbabilityMeasure Profile} {t : ℝ≥0} {α E c R a η : ℝ}
  {ξ : Trajectory} {y : ℤ}

theorem time_zero (t : ℝ≥0) : (0:ℝ) - -(t:ℝ) = t := by ring

private theorem high_annulus_of_escape (ht : 0 < t) (hc : 0 < c) (hα : α ≤ 1/2)
    (ha : 0 < a) (hη : 0 < η) (hR : 1 ≤ R)
    (hE : 0 ≤ E) (hsmall : 4 / (lowerFactor c*a) * E ≤ R * beta t)
    (h : Slab t c α E (sample (-t) 0 ξ))
    (ho : passageScore 0 0 (sample (-t) 0 ξ) ≠ ⊥ →
      H (-t) 0 ξ - H 0 0 ξ ≤ Q0 t 0 0 (sample (-t) 0 ξ))
    (hy : Maximizes (-t) 0 y 0 ξ) (hy' : radius t y ≤ 2*R)
    (hcost : a * R^(1+η) * beta t ≤ radialCost t y) :
    ξ ∈ HighAnnulus t (lowerFactor c*a/2) η R := by
  have hd := lowerFactor_pos hc
  obtain ⟨h₁,h₂⟩ := maximizing_cost hy (time_zero t)
  have hl := (h.lower ht hc hα hE h₁).2
  have h₀ := AccuratePair.iff.mp (h.2.2.origin (y := 0) (by simp; positivity))
  have hv := (ho h₀.1).trans ((sub_le_iff_le_add.mp (abs_le.mp h₀.2).2))
  simp only [shapeCost,Int.cast_zero,sub_zero,zero_div,loss_zero,mul_zero,zero_add,
    add_zero] at hv
  have hr := zero_lt_one.trans_le hR
  have hm := maxSpeed_pos
  have hw : |(y : ℝ)| ≤ 2*R*maxSpeed * spatialWidth t := by
    rw [mul_assoc (2*R)]
    exact (div_le_iff₀ (mul_pos hm (spatialWidth_pos ht))).mp hy'
  have hi := (maxIncrement_spec (-(t:ℝ)) ht (show 0 ≤ 2*R*maxSpeed by positivity) ξ).2
    ⟨y,hw,rfl⟩
  have he : 4*E ≤ lowerFactor c*a*R*beta t := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (mul_pos hd ha)] at hsmall
    linarith only [hsmall]
  have hb := beta_pos t
  have hh : R ≤ R^(1+η) := by
    simpa using rpow_le_rpow_of_exponent_le hR (show (1 : ℝ) ≤ 1+η by linarith)
  have he' := he.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh (mul_pos hd ha).le) hb.le)
  change lowerFactor c*a/2 * R^(1+η) * beta t ≤ _
  linarith only [he',mul_le_mul_of_nonneg_left hcost hd.le,hl,h₂,hv,
    (le_abs_self _).trans hi]

theorem rough_escape (hπ : StationarySlopes ρ) (hk : LocalKernel 0.99)
    (hg : SuperlinearLoss) (hc : 0 < c) :
    ∃ H D η : ℝ, 0 < H ∧ 0 < D ∧ 0 < η ∧
      ∀ t : ℝ≥0, 1 ≤ t → ∀ α E R : ℝ, α ≤ 1/2 → 0 ≤ E → 1 ≤ R → H*E ≤ R*beta t →
        (joint hπ).real (escape t 0 R) ≤
          (clocks t).real {ω | ¬Slab t c α E ω} + D/R^η := by
  obtain ⟨a,η,ha,hη,h⟩ := hg.radial
  have hd := lowerFactor_pos hc
  obtain ⟨D,hD,hD'⟩ := annulus_sum hπ hk (show 0 < lowerFactor c*a/2 by positivity) hη
  refine ⟨4/(lowerFactor c*a),D,η,by positivity,hD,hη,?_⟩
  intro t ht α E R hα hE hR hsmall
  have ht' := zero_lt_one.trans_le ht
  have hb := beta_pos t
  have hr := zero_lt_one.trans_le hR
  have hp := (sample_law hπ (time_zero t)).measureReal_preimage
    (slab_measurable t c α E).compl.nullMeasurableSet
  apply le_trans _ ((measureReal_union_le _ _).trans (add_le_add hp.le (hD' t ht R hR)))
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [offer_cost hπ (time_zero t)] with ξ ho
  rintro ⟨y,hy,hy'⟩
  rw [sub_zero] at hy'
  by_cases he : Slab t c α E (sample (-t) 0 ξ)
  · right
    obtain ⟨n,h₁,h₂⟩ := dyadic_annulus hr hy'
    have h₃ := le_mul_of_one_le_right hr.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := n))
    have h₄ := hR.trans h₃
    have h₅ := (he.lower ht' hc hα hE (maximizing_cost hy (time_zero t)).1).1
    exact Set.mem_iUnion.mpr ⟨n,high_annulus_of_escape ht' hc hα ha hη h₄ hE
      (hsmall.trans (mul_le_mul_of_nonneg_right h₃ hb.le)) he (ho 0 0) hy h₂ (h ht' h₅ h₄ h₁)⟩
  · exact .inl he

end
end KPZ.Fields
