module

public import KPZ.Fields.Column

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Equilibrium Intervals Real

variable {ρ : ProbabilityMeasure Profile} {t : ℝ≥0} {R B : ℝ}

theorem vertical_bound (hπ : StationarySlopes ρ) (ht : 0 < t)
    (hR : 0 ≤ R) (hB : B*(maxSpeed*spatialWidth t) ≤ R*spatialWidth t) (E F : ℝ) :
    (joint hπ).real {ξ | E+F < |H 0 0 ξ - H (-t) 0 ξ|} ≤
      (joint hπ).real (escape t 0 B) +
      ((ρ : Measure Profile).real {y | E < excursion (window 0 ⌊R*spatialWidth t⌋₊) y} +
       (clocks t).real {ω | ¬Column t (R*spatialWidth t) F ω}) := by
  have hc := (sample_law hπ (time_zero t)).measureReal_preimage
    (column_measurable t (R*spatialWidth t) F).compl.nullMeasurableSet
  have he := (state_law hπ (-t)).measureReal_preimage
    (measurableSet_lt (measurable_const (a := E))
      (excursion_continuous (window 0 ⌊R*spatialWidth t⌋₊)).measurable).nullMeasurableSet
  apply le_trans _ ((measureReal_union_le _ _).trans (add_le_add le_rfl
    ((measureReal_union_le _ _).trans (add_le_add he.le hc.le))))
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [maximizing_exists hπ (neg_nonpos.mpr t.coe_nonneg)] with ξ h hn
  by_contra hh
  have hw : Column t (R*spatialWidth t) F (sample (-t) 0 ξ) :=
    by_contra fun h' => hh (.inr (.inr h'))
  have hi : maxIncrement (-t) t R ξ ≤ E := le_of_not_gt fun h' => hh (.inr (.inl h'))
  obtain ⟨y,hy⟩ := h 0
  have h₁ := (escape_radius (fun h' => hh (.inl h')) ht hy).trans hB
  rw [Int.cast_zero,sub_zero] at h₁
  have h₂ := hw y h₁
  rw [(maximizing_cost hy (time_zero t)).2,abs_sub_comm] at h₂
  have h₃ := (maxIncrement_spec (-t) ht hR ξ).2 ⟨y,h₁,rfl⟩
  apply not_le_of_gt hn
  rw [add_comm]
  exact (abs_sub_le _ _ _).trans (add_le_add h₂ (h₃.trans hi))

theorem temporal_tail (hπ : StationarySlopes ρ) (ha : AngularContraction)
    (hc : CenteredTail) (hg : BetaGrowth) (hs : SuperlinearLoss) :
    ∃ C p : ℝ, 0 < C ∧ 0 < p ∧ ∀ t : ℝ≥0, 1 ≤ t → ∀ u : ℝ, 1 ≤ u →
      (joint hπ).real {ξ | C*beta t*u^p < |H 0 0 ξ - H (-t) 0 ξ|} ≤ C*exp (-u) := by
  obtain ⟨A,q,hA,hq,ho⟩ := optimizer_tail hπ ha hc hg hs
  let D := 1+A*maxSpeed
  have hD : 1 ≤ D := le_add_of_nonneg_right (mul_pos hA maxSpeed_pos).le
  obtain ⟨C,p,hC,hp,he⟩ := profile_tail hπ ha hc hg hs hD hq.le
  obtain ⟨F,r,hF,_,hf⟩ := column_bounds ha hc hg hD hq.le
  refine ⟨A+C+F,max p r,by positivity,hp.trans_le (le_max_left _ _),?_⟩
  intro t ht u hu
  have ht₀ := zero_lt_one.trans_le ht
  have hu₀ := zero_lt_one.trans_le hu
  have hR : 0 ≤ D*u^q := mul_nonneg (zero_le_one.trans hD) (by positivity)
  have hb : A*u^q*(maxSpeed*spatialWidth t) ≤ D*u^q*spatialWidth t := by
    unfold D
    linarith only [mul_pos (rpow_pos_of_pos hu₀ q) (spatialWidth_pos ht₀)]
  apply le_trans _ ((vertical_bound hπ ht₀ hR hb (C*beta t*u^p) (F*beta t*u^r)).trans
    ((add_le_add (ho t ht 0 u hu) (add_le_add (he t ht u hu) (hf t ht u hu))).trans_eq (by ring)))
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ξ hξ
  simp only [Set.mem_ofPred_eq] at hξ ⊢
  apply lt_of_le_of_lt _ hξ
  linarith only [larger_error t hC le_rfl (le_max_left p r) hu,
    larger_error t hF le_rfl (le_max_right p r) hu,
    mul_pos (mul_pos hA (beta_pos t)) (rpow_pos_of_pos hu₀ (max p r))]

end
end KPZ.Fields
