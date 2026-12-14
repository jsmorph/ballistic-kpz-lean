module

public import KPZ.Equilibrium.Tightness

@[expose] public section

namespace KPZ.Equilibrium

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

variable {π : ProbabilityMeasure Profile} {φ : ℕ → ℕ}

theorem Limit.transition (h : Limit π φ) (t : ℝ≥0) (f : Profile × Slice → ℝ)
    (hm : Measurable f) (hc : ∀ ω, Regular ω → Continuous fun y => f (y,ω))
    {C : ℝ} (hb : ∀ p, ‖f p‖ ≤ C) :
    Tendsto (fun n => (∑ k ∈ Finset.range (gridCount (φ n)),
      ∫ p, f p ∂(flatLaw (gridTime (φ n) k)).prod (clocks t)) / gridCount (φ n))
      atTop (𝓝 (∫ p, f p ∂(π : Measure Profile).prod (clocks t))) := by
  let g (y : Profile) := ∫ ω, f (y,ω) ∂clocks t
  have hg : Continuous g := continuous_of_dominated
    (F := fun y ω => f (y,ω)) (fun _ => (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    (fun _ => Eventually.of_forall fun _ => hb _) (integrable_const C)
    ((regular_ae t).mono hc)
  have hgb (y : Profile) : ‖g y‖ ≤ C := by
    simpa only [probReal_univ,mul_one] using
      (norm_integral_le_of_norm_le_const (μ := clocks t) (f := fun ω => f (y,ω))
        (Eventually.of_forall fun _ => hb _))
  let G : BoundedContinuousFunction Profile ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨g,hg⟩ (C+C) (fun y z => by
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (add_le_add (hgb y) (hgb z)))
  have hi (μ : Measure Profile) [IsProbabilityMeasure μ] : Integrable f (μ.prod (clocks t)) :=
    Integrable.of_bound hm.aestronglyMeasurable C (Eventually.of_forall hb)
  rw [integral_prod _ (hi _)]
  apply (h.test G).congr
  intro n
  rw [average_integral _ (fun _ => G.integrable _)]
  congr 1
  exact Finset.sum_congr rfl fun k _ => (integral_prod _ (hi _)).symm

theorem Limit.after (h : Limit π φ) (t : ℝ≥0) (F : BoundedContinuousFunction Profile ℝ) :
    Tendsto (fun n => (∑ k ∈ Finset.range (gridCount (φ n)),
      ∫ y, F y ∂flatLaw (gridTime (φ n) k + t)) / gridCount (φ n))
      atTop (𝓝 (∫ p, F (advance p.1 p.2) ∂(π : Measure Profile).prod (clocks t))) := by
  apply (h.transition t (fun p => F (advance p.1 p.2))
    (F.continuous.measurable.comp measurable_advance)
    (fun _ hω => F.continuous.comp (continuous_advance hω))
    (fun _ => F.norm_coe_le_norm _)).congr
  intro n
  congr 1
  exact Finset.sum_congr rfl fun k _ =>
    integral_preserving (flat_advance _ t) F.continuous.measurable

theorem Limit.truncated_rise (h : Limit π φ) (t : ℝ≥0) (i : ℤ) (m : ℕ) :
    (∫ p, min |rise i p.1 p.2| (m : ℝ) ∂(π : Measure Profile).prod (clocks t)) ≤ speed * t := by
  have hb (p : Profile × Slice) : ‖min |rise i p.1 p.2| (m : ℝ)‖ ≤ m :=
    (Real.norm_of_nonneg (le_min (abs_nonneg _) (Nat.cast_nonneg _))).le.trans (min_le_right _ _)
  apply le_of_tendsto_of_tendsto' (h.transition t (fun p => min |rise i p.1 p.2| (m : ℝ))
    ((continuous_abs.measurable.comp (measurable_rise i)).min measurable_const)
    (fun _ hω => (continuous_rise hω i).abs.min continuous_const) hb)
    ((budget_limit t).comp h.subsequence.tendsto_atTop)
  intro n
  apply le_trans _ (budget_bound (φ n) t)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro k _
  rw [← flat_growth _ _ i]
  apply integral_mono_of_nonneg _ (flat_growth_integrable _ _ _)
  · filter_upwards [Measure.quasiMeasurePreserving_snd.ae (regular_ae t)] with p hp
    exact (min_le_left _ _).trans (abs_of_nonneg (rise_nonneg hp i p.1)).le
  exact Eventually.of_forall fun _ => le_min (abs_nonneg _) (Nat.cast_nonneg _)

theorem Limit.growth_upper (h : Limit π φ) (t : ℝ≥0) (i : ℤ) :
    Integrable (fun p => rise i p.1 p.2) ((π : Measure Profile).prod (clocks t)) ∧
      (∫ p, rise i p.1 p.2 ∂(π : Measure Profile).prod (clocks t)) ≤ speed * t := by
  let μ := (π : Measure Profile).prod (clocks t)
  let f (p : Profile × Slice) := rise i p.1 p.2
  let F (n : ℕ) (p : Profile × Slice) := min |f p| (n : ℝ)
  have hm (n : ℕ) : Measurable (F n) := (continuous_abs.measurable.comp (measurable_rise i)).min measurable_const
  have hn (n : ℕ) (p : Profile × Slice) : 0 ≤ F n p := le_min (abs_nonneg _) (Nat.cast_nonneg _)
  have hi (n : ℕ) : Integrable (F n) μ := Integrable.of_bound
    (hm n).aestronglyMeasurable n (Eventually.of_forall fun p =>
      (Real.norm_of_nonneg (hn n p)).le.trans (min_le_right _ _))
  have hb : ∫⁻ p, ENNReal.ofReal (f p) ∂μ ≤ ENNReal.ofReal (speed * t) := by
    apply le_trans (b := ∫⁻ p, ⨆ n, ENNReal.ofReal (F n p) ∂μ)
    · apply lintegral_mono
      intro p
      obtain ⟨n,hn'⟩ := exists_nat_ge |f p|
      exact le_iSup_of_le n (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (le_min (le_refl _) hn')))
    rw [lintegral_iSup (fun n => (hm n).ennreal_ofReal) (fun a b hab p =>
      ENNReal.ofReal_le_ofReal (min_le_min le_rfl (Nat.cast_le.mpr hab)))]
    apply iSup_le
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (Eventually.of_forall (hn n))]
    exact ENNReal.ofReal_le_ofReal (h.truncated_rise t i n)
  have hnn : 0 ≤ᵐ[μ] f := (Measure.quasiMeasurePreserving_snd.ae (regular_ae t)).mono
    (fun p hp => rise_nonneg hp i p.1)
  have hI : Integrable f μ :=
    ⟨(measurable_rise i).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hnn).mpr (hb.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hI hnn] at hb
  exact ⟨hI,(ENNReal.ofReal_le_ofReal_iff (mul_nonneg speed_pos.le t.coe_nonneg)).mp hb⟩

end
end KPZ.Equilibrium
