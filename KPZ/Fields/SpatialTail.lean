module

public import KPZ.Fields.Oscillation
public import KPZ.Fields.EscapeIteration

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Equilibrium Intervals Real

variable {ρ : ProbabilityMeasure Profile} {t s : ℝ≥0} {D q C p u : ℝ}

private theorem window_cover (ht : 0 < t) (hs : t ≤ s)
    (hD : 1 ≤ D) (hC : 0 < C) (hu : 1 ≤ u) (q p : ℝ) :
    D*u^q*spatialWidth t + C*u^p*(maxSpeed*spatialWidth s) ≤
      (D+C*maxSpeed)*u^(max q p)*spatialWidth s := by
  have hu₀ := zero_lt_one.trans_le hu
  have hD₀ := zero_lt_one.trans_le hD
  have h₁ := mul_le_mul
    (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hu (le_max_left q p)) hD₀.le)
    (spatialWidth_mono ht hs) (spatialWidth_pos ht).le (by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hu (le_max_right q p))
    (mul_pos hC (mul_pos maxSpeed_pos (spatialWidth_pos (ht.trans_le hs)))).le
  linarith only [h₁,h₂]

theorem spatial_tail (hπ : StationarySlopes ρ) (ha : AngularContraction)
    (hc : CenteredTail) (hg : BetaGrowth) (hs : SuperlinearLoss)
    (hD : 1 ≤ D) (hq : 0 ≤ q) :
    ∃ C p : ℝ, 0 < C ∧ 0 < p ∧ ∀ t : ℝ≥0, 1 ≤ t → ∀ u : ℝ, 1 ≤ u →
      (joint hπ).real {ξ | C*beta t*u^p < maxIncrement 0 t (D*u^q) ξ} ≤ C*exp (-u) := by
  obtain ⟨C,p,hC,hp,h⟩ := optimizer_tail hπ ha hc hg hs
  have hd := hD.trans (le_add_of_nonneg_right (mul_pos hC maxSpeed_pos).le)
  obtain ⟨L,P,δ,hL,hP,hδ,h₁⟩ := window_bounds ha hc hg hd (hq.trans (le_max_left q p))
  obtain ⟨T,hT⟩ := eventually_atTop.mp h₁
  let K := max 1 T
  have hK : 1 ≤ K := le_max_left _ _
  have hk := NNReal.coe_pos.mpr (zero_lt_one.trans_le hK)
  let B := max (2*C+L) (2*L*K)
  refine ⟨B,1/δ+P,lt_max_of_lt_left (by positivity),by positivity,?_⟩
  intro t ht u hu
  have ht₀ := zero_lt_one.trans_le ht
  have hu₀ := zero_lt_one.trans_le hu
  have hD₀ := zero_lt_one.trans_le hD
  have hKt := one_le_mul_of_one_le_of_one_le hK ht
  obtain ⟨s,hs',hu',hb⟩ := long_time hKt hδ hu
  have hs₁ := hKt.trans hs'
  have hs₂ := (le_mul_of_one_le_left ht₀.le hK).trans hs'
  have hs₃ : T ≤ s := (le_max_right _ _).trans
    ((le_mul_of_one_le_right (zero_lt_one.trans_le hK).le ht).trans hs')
  have hR := window_cover ht₀ hs₂ hD hC hu q p
  have hw := hT s hs₃ u hu hu'
  have ho := oscillation_bound hπ ht₀ (zero_lt_one.trans_le hs₁)
    (show 0 ≤ D*u^q by positivity) (show 0 ≤ C*u^p by positivity)
    (L*beta s*u^P) hR (fun x => h s hs₁ x u hu)
  apply le_trans _ (ho.trans ((add_le_add le_rfl hw).trans ?_))
  · apply measureReal_mono _ (measure_ne_top _ _)
    intro ξ hξ
    simp only [Set.mem_ofPred_eq] at hξ ⊢
    apply lt_of_le_of_lt _ hξ
    have he := hb.trans (mul_le_mul_of_nonneg_left (beta_scale_upper ht₀ hK)
      (rpow_pos_of_pos hu₀ _).le)
    have hh := mul_le_mul_of_nonneg_right (show 2*L*K ≤ B from le_max_right _ _)
      (mul_pos (beta_pos t) (rpow_pos_of_pos hu₀ (1/δ+P))).le
    rw [rpow_add hu₀] at hh ⊢
    linarith only [hh,mul_le_mul_of_nonneg_left he (show 0 ≤ 2*L*u^P by positivity)]
  · linarith only [mul_le_mul_of_nonneg_right (show 2*C+L ≤ B from le_max_left _ _) (exp_pos (-u)).le]

theorem profile_tail (hπ : StationarySlopes ρ) (ha : AngularContraction)
    (hc : CenteredTail) (hg : BetaGrowth) (hs : SuperlinearLoss)
    (hD : 1 ≤ D) (hq : 0 ≤ q) :
    ∃ C p : ℝ, 0 < C ∧ 0 < p ∧ ∀ t : ℝ≥0, 1 ≤ t → ∀ u : ℝ, 1 ≤ u →
      (ρ : Measure Profile).real
        {y | C*beta t*u^p < excursion (window 0 ⌊D*u^q*spatialWidth t⌋₊) y} ≤ C*exp (-u) := by
  obtain ⟨C,p,hC,hp,h⟩ := spatial_tail hπ ha hc hg hs hD hq
  refine ⟨C,p,hC,hp,?_⟩
  intro t ht u hu
  rw [← (state_law hπ 0).measureReal_preimage
    (measurableSet_lt measurable_const (excursion_continuous _).measurable).nullMeasurableSet]
  exact h t ht u hu

end
end KPZ.Fields
