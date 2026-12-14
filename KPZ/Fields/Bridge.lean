module

public import KPZ.Fields.TwoPanels

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration

variable {s t : ℝ≥0} {A D : ℝ}

def CentralMean (t : ℝ≥0) (D : ℝ) : Prop :=
  ∀ x : ℤ, |(x : ℝ)| ≤ 32 * spatialWidth t → B t x ≤ D * beta t

def Bridges (s : ℝ≥0) (A : ℝ) : Prop :=
  ∀ x y : ℤ, |(y : ℝ)-x| ≤ spatialWidth s →
    1/2 ≤ (clocks s).real {ω | Affordable s x y A ω}

theorem bridge_probability (hc : CenteredTail) (ha : AngularContraction) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ s : ℝ≥0 in atTop, ∀ D : ℝ, 1 ≤ D →
      CentralMean s D → Bridges s (K*D*beta s) := by
  obtain ⟨C,p,d,hC,_,hd,h⟩ := hc.relative
  obtain ⟨_,_,hangle⟩ := ha.shape
  have he := tendsto_exp_neg_atTop_nhds_zero.const_mul (C+6)
  rw [mul_zero] at he
  obtain ⟨u,hu,he⟩ := ((eventually_ge_atTop 1).and
    (he.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2)))).exists
  have h₀ := zero_lt_one.trans_le hu
  have ht := NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hg := cone_accuracy (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (1/2 : ℝ) < 1)
    zero_lt_one (by norm_num : (1/8 : ℝ)+1/2 < 3/4) (by norm_num)
  refine ⟨2 + C*u^p,by positivity,?_⟩
  filter_upwards [h,hangle,hg,eventually_gt_atTop 0,
    ((tendsto_rpow_atTop hd).comp ht).eventually_ge_atTop u,
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/8)).comp ht).eventually_ge_atTop u]
    with s h hangle hg hs hd₁ hd₂ D hD hm x y hxy
  have hp := NNReal.coe_pos.mpr hs
  have hb := beta_pos s
  have hd : |((y-x : ℤ) : ℝ)| ≤ 32*spatialWidth s := by
    rw [Int.cast_sub]
    linarith [spatialWidth_pos hs]
  have hz := (hangle _ hd).1
  have hv : |((y-x : ℤ) : ℝ)| ≤ s/2 := by
    rw [Int.cast_zero,sub_zero,abs_div,abs_of_pos hp,div_le_iff₀ hp] at hz
    linarith
  suffices (clocks s).real {ω | Affordable s x y ((2+C*u^p)*D*beta s) ω}ᶜ ≤ 1/2 by
    rw [probReal_compl_eq_one_sub (affordable_measurable _ _ _ _)] at this
    linarith
  apply (affordable_shift _ _ _ _).trans
  apply le_trans _ ((measureReal_union_le _ _).trans ((add_le_add
    (h _ hu hd₁ _ hv 1 zero_lt_one le_rfl) (hg _ hu hd₂)).trans ?_))
  · apply measureReal_mono _ (measure_ne_top _ _)
    intro ω hw
    by_contra hh
    have h₁ := le_of_not_gt (show ¬1 * B s (y-x) + C * beta s * u^p / 1 <
        |Q0 s 0 (y-x) ω - B s (y-x)| from fun e => hh (.inl e))
    have h₂ : ConeAccurate s 0 (1/2) (1*(s : ℝ)^(3/4 : ℝ)) ω :=
      by_contra fun hn => hh (.inr hn)
    obtain ⟨k,hk,_⟩ := h₂ 0 (y-x) (by simp) hz
    apply hw
    refine ⟨k,hk,?_⟩
    rw [Q0,score0_eq hk,one_mul,div_one] at h₁
    have h₃ := mul_le_mul_of_nonneg_right hD (show 0 ≤ C * beta s * u^p by positivity)
    linarith only [(abs_le.mp h₁).2,hm _ hd,h₃]
  · linarith only [he]

/-- Conditioning only on the first clock sample permits the choice of the bridge endpoints
to depend on that sample. -/
theorem bridge_section {F : Set Slice} {E : Set (Slice × Slice)}
    (hF : MeasurableSet F) (hE : MeasurableSet E)
    (h : ∀ᵐ ω ∂clocks t, ω ∈ F → 1/2 ≤ (clocks s).real (Prod.mk ω ⁻¹' E)) :
    (clocks t).real F ≤ 2 * ((clocks t).prod (clocks s)).real E := by
  let f := F.indicator (fun _ => (1/2 : ℝ))
  let g := E.indicator (fun _ => (1 : ℝ))
  have hf : Integrable f (clocks t) := (integrable_const _).indicator hF
  have hg : Integrable g ((clocks t).prod (clocks s)) := (integrable_const _).indicator hE
  have hi : (∫ ω, f ω ∂clocks t) ≤ ∫ p, g p ∂(clocks t).prod (clocks s) := by
    rw [integral_prod _ hg]
    apply integral_mono_ae hf hg.integral_prod_left
    filter_upwards [h] with ω hw
    have he : (∫ η, g (ω,η) ∂clocks s) = (clocks s).real (Prod.mk ω ⁻¹' E) := by
      have hgm : MeasurableSet (Prod.mk ω ⁻¹' E) := hE.preimage measurable_prodMk_left
      have hh : (fun η => g (ω,η)) = (Prod.mk ω ⁻¹' E).indicator (fun _ => (1 : ℝ)) := by
        ext η
        by_cases hp : (ω,η) ∈ E <;> simp [g,hp]
      rw [hh,integral_indicator_const _ hgm,smul_eq_mul,mul_one]
    simp only [he,f]
    by_cases hω : ω ∈ F
    · rw [Set.indicator_of_mem hω]
      exact hw hω
    · rw [Set.indicator_of_notMem hω]
      exact measureReal_nonneg
  unfold f g at hi
  rw [integral_indicator_const _ hF,integral_indicator_const _ hE,
    smul_eq_mul,smul_eq_mul] at hi
  linarith

end
end KPZ.Fields
