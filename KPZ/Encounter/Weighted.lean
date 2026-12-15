module

public import KPZ.Encounter.Mass

@[expose] public section

namespace KPZ.Encounter

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Response Intervals Calibration
open Response.Coordinates
open Response.Coordinates.Annulus
open Marks (Slices Marked cutsLaw marked_at)
open Experiment Real

variable {e : Experiment} {n N a : ℝ≥0} {g D L R B p : ℝ}

theorem cut_bound {F : Set Input} (hn : 8 ≤ (n:ℝ))
    (he : e.Admissible ⌊(n:ℝ)^2⌋₊ g) (hg : 0 < g)
    (hD : 0 ≤ D) (hL : 4+3*D ≤ L) (hR : 6 ≤ R)
    (ha : 0 < a) (ht : a ≤ N) (hF : MeasurableSet F)
    (hc : ∀ᵐ y ∂law, y ∉ F → Narrow e.A a N (8*L) (R/2) (timeline y) ∧
      Narrow e.B a N (8*L) (R/2) (timeline y)) :
    cutMass N a (missed e n D L R (e.clipped n L)) ≤
      (∫⁻ y in F, ∑' x, Annulus.weight e N x y a ∂law) +
      ENNReal.ofReal (6*L^2*(cutsLaw N a).real (Truncation.exception n 0 D)) := by
  have hl : 1 ≤ L := by linarith
  have hl' := zero_le_one.trans hl
  have h := split_law N (a := a) ⟨NNReal.coe_pos.mpr ha,NNReal.coe_le_coe.mpr ht⟩
  have hp := h.quasiMeasurePreserving.ae (marked_at N a)
  have hm := (Truncation.exception_measurable n 0 D).preimage h.measurable
  have hm' := missed_measurable (e.clipped_measurable n L) e n D L R
  have hmiss (z : ℤ) (p : Slices) : missed e n D L R (e.clipped n L) z p ≤ e.clipped n L z p := by
    by_cases hh : Ready e n D L R z p
    · simpa [missed,hh] using e.clipped_nonneg n hl' z p
    · simp [missed,hh]
  rw [cutMass,← h.lintegral_comp (Measurable.tsum fun z =>
    (hm' z).ennreal_ofReal),← lintegral_add_compl _ hF]
  refine add_le_add (lintegral_mono_ae ?_) ?_
  · filter_upwards [ae_restrict_of_ae hp] with y hy
    exact tsum_le_tsum fun x => ENNReal.ofReal_le_ofReal ((hmiss x _).trans
      (e.clipped_le n hl' hy x))
  rw [← h.measureReal_preimage (Truncation.exception_measurable n 0 D).nullMeasurableSet,
    ENNReal.ofReal_mul (by positivity : 0 ≤ 6*L^2),ofReal_measureReal,← setLIntegral_const,
    ← lintegral_indicator hm]
  refine le_trans (lintegral_mono_ae ?_) (setLIntegral_le_lintegral Fᶜ _)
  have hj := timeline_law.quasiMeasurePreserving.ae (concat a.coe_nonneg
    (NNReal.coe_le_coe.mpr ht))
  filter_upwards [ae_restrict_of_ae hp,ae_restrict_mem hF.compl,
    ae_restrict_of_ae hc,ae_restrict_of_ae hj] with y hy hy' hc hj
  by_cases hb : split N a y ∈ Truncation.exception n 0 D
  · rw [Set.indicator_of_mem (show y ∈ split N a ⁻¹' Truncation.exception n 0 D from hb)]
    exact (tsum_le_tsum fun x => ENNReal.ofReal_le_ofReal (hmiss x _)).trans
      (clipped_sum (he.separated hg) hl hy n)
  obtain ⟨h₁,h₂⟩ := hc hy'
  have hz (x : ℤ) : ENNReal.ofReal (missed e n D L R (e.clipped n L) x (split N a y)) = 0 := by
    by_cases hx : 0 < e.combined x (split N a y)
    · have hr := ready_at hn he hy hb hD hL rfl hj.symm h₁ h₂ hR hx
      simp [missed,hr]
    · exact ENNReal.ofReal_eq_zero.mpr
        (((hmiss _ _).trans (e.clipped_le n hl' hy x)).trans (not_lt.mp hx))
  simp only [hz,tsum_zero,zero_le]

theorem total_bound {δ T : ℝ} (hn : 8 ≤ (n:ℝ))
    (he : e.Admissible ⌊(n:ℝ)^2⌋₊ g) (hg : 0 < g)
    (hD : 0 ≤ D) (hL : 4+3*D ≤ L) (hR : 6 ≤ R) (hB : 0 < B)
    (ha : Common e.A N B (8*L) (R/2) p)
    (hb : Common e.B N B (8*L) (R/2) p)
    (hδ : ∀ t : ℝ≥0, t ≤ N → (cutsLaw N t).real (Truncation.exception n 0 D) ≤ δ)
    (hT : (∫⁻ y, totalWeight e N y ^ 2 ∂law) ≤ ENNReal.ofReal T ^ 2) :
    timeMass N (Set.Icc B ((N:ℝ)/2)) (missed e n D L R e.combined) ≤
      ENNReal.ofReal T * (ENNReal.ofReal (2*p))^(1/2:ℝ) + ENNReal.ofReal (6*L^2*δ*N) +
        weightMass N (e.discarded n L) := by
  obtain ⟨G,hG,hg',h₁⟩ := ha
  obtain ⟨H,hH,hh',h₂⟩ := hb
  let F := G ∪ H
  have hF := hG.union hH
  have h₃ : law F ≤ ENNReal.ofReal (2*p) := by
    rw [two_mul,← ofReal_measureReal (measure_ne_top law F)]
    exact ENNReal.ofReal_le_ofReal ((measureReal_union_le _ _).trans (add_le_add hg' hh'))
  have h₄ := (weighted_event hT F).trans (mul_le_mul_right
    (ENNReal.rpow_le_rpow h₃ (by norm_num : (0:ℝ) ≤ 1/2)) _)
  unfold totalWeight accumulated at h₄
  rw [lintegral_lintegral_swap
    (Measurable.tsum (Annulus.weight_measurable e N)).aemeasurable] at h₄
  have hI : Set.Icc B ((N:ℝ)/2) ⊆ Set.Ioc (0:ℝ) N :=
    fun _ h => ⟨hB.trans_le h.1,h.2.trans (half_le_self N.coe_nonneg)⟩
  refine (cut_loss e hI n D L R).trans (add_le_add ?_ le_rfl)
  refine le_trans ?_ (add_le_add h₄ le_rfl)
  rw [ENNReal.ofReal_mul' N.coe_nonneg,show ENNReal.ofReal (N:ℝ) = volume (Set.Ioc (0:ℝ) N) by simp,
    ← setLIntegral_const,← lintegral_add_right _ measurable_const]
  refine le_trans ?_ (lintegral_mono_set hI)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  let a := t.toNNReal
  have ha : (a:ℝ) = t := Real.coe_toNNReal _ (hB.le.trans ht.1)
  have h₅ := ht.1.trans_eq ha.symm
  have h₆ := ha.trans_le ht.2
  have h₇ := NNReal.coe_le_coe.mp (h₆.trans (half_le_self N.coe_nonneg))
  have hc : ∀ᵐ y ∂law, y ∉ F → Narrow e.A a N (8*L) (R/2) (timeline y) ∧
      Narrow e.B a N (8*L) (R/2) (timeline y) := by
    filter_upwards [h₁ a h₅ h₆,h₂ a h₅ h₆] with y h₁ h₂ hy
    exact ⟨h₁ (fun h => hy (.inl h)),h₂ (fun h => hy (.inr h))⟩
  rw [← ha]
  exact (cut_bound hn he hg hD hL hR (NNReal.coe_pos.mp (hB.trans_le h₅)) h₇ hF hc).trans
    (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (hδ _ h₇) (by positivity))))

end
end KPZ.Encounter
