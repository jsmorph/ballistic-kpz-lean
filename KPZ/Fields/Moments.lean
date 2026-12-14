module

public import KPZ.Fields.TemporalTail
public import KPZ.Response.TailMoments

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Equilibrium Intervals Real Response

variable {ρ : ProbabilityMeasure Profile} {D : ℝ} {p : ℝ≥0∞}

theorem norms_of_exponential {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hp : 1 ≤ p) (hp' : p ≠ ∞) {C : ℝ} (hC : 0 < C) (r : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {f : Ω → ℝ} {b : ℝ}, 0 < b → Measurable f →
      (∀ u : ℝ, 1 ≤ u → μ.real {x | C*b*u^r < |f x|} ≤ C*exp (-u)) →
      NormBound μ f p (K*b) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max 0 (r*p.toReal))
  have hm₀ : 0 < m := by exact_mod_cast (le_max_left _ _).trans_lt hm
  have hm' := (le_max_right _ _).trans hm.le
  let A := C * (Nat.factorial (m+2) : ℝ)
  have hA : 0 < A := by unfold A; positivity
  have hS := shellSum_pos
  refine ⟨(1+2^m*A*shellSum)^p.toReal⁻¹*C,by positivity,?_⟩
  intro f b hb hf h
  rw [mul_assoc]
  apply norm_of_tail hp hp' hm₀ hm' (mul_pos hC hb) hA hf
  intro u hu
  rw [mul_comm]
  apply (h u hu).trans
  have hu₀ := zero_lt_one.trans_le hu
  have h₁ := (div_le_iff₀ (by positivity : 0 < (Nat.factorial (m+2) : ℝ))).mp
    (pow_div_factorial_le_exp u hu₀.le (m+2))
  unfold A
  rw [mul_div_assoc,exp_neg]
  apply mul_le_mul_of_nonneg_left _ hC.le
  rw [inv_eq_one_div,div_le_div_iff₀ (exp_pos _) (by positivity),one_mul,mul_comm]
  exact h₁


theorem window_moments (hπ : StationarySlopes ρ) (ha : AngularContraction)
    (hc : CenteredTail) (hg : BetaGrowth) (hs : SuperlinearLoss)
    (hD : 1 ≤ D) (hp : 1 ≤ p) (hp' : p ≠ ∞) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ≥0, 1 ≤ t →
      NormBound (ρ : Measure Profile) (excursion (window 0 ⌊D*spatialWidth t⌋₊)) p (C*beta t) := by
  obtain ⟨C,r,hC,_,h⟩ := profile_tail hπ ha hc hg hs hD (le_refl 0)
  obtain ⟨K,hK,hn⟩ := norms_of_exponential (μ := (ρ : Measure Profile)) hp hp' hC r
  refine ⟨K,hK,?_⟩
  intro t ht
  apply hn (beta_pos t) (excursion_continuous _).measurable
  intro u hu
  simpa only [rpow_zero,mul_one,abs_of_nonneg (excursion_nonneg _ _)] using h t ht u hu

theorem profile_moments (hπ : StationarySlopes ρ) (ha : AngularContraction)
    (hc : CenteredTail) (hg : BetaGrowth) (hs : SuperlinearLoss) :
    ∀ m : ℕ, 0 < m → ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ i : ℤ,
      (i.natAbs:ℝ) ≤ spatialWidth t →
      NormBound (ρ : Measure Profile) (fun y => (pin y i : ℝ)) m (C*beta t) := by
  intro m hm
  have hm' : 1 ≤ (m : ℝ≥0∞) := by exact_mod_cast (Nat.succ_le_of_lt hm)
  obtain ⟨C,hC,h⟩ := window_moments hπ ha hc hg hs (le_refl 1) hm' (by finiteness)
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop 1] with t ht i hi
  have h' := h t ht
  rw [one_mul] at h'
  have hi' : i ∈ window 0 ⌊spatialWidth t⌋₊ := by rw [mem_window,sub_zero]; exact Nat.le_floor hi
  have hl (y : Profile) : ‖(pin y i : ℝ)‖ ≤ excursion (window 0 ⌊spatialWidth t⌋₊) y := by
    rw [Real.norm_eq_abs]
    exact pin_le_excursion hi' y
  have hf := ((continuous_coordinate i).comp continuous_pin).measurable
  exact ⟨h'.finite.mono' hf.aestronglyMeasurable (Eventually.of_forall hl),
    (lpNorm_mono_real h'.finite hl).trans h'.bound⟩

theorem stationary_intrinsic_upper (hπ : StationarySlopes ρ) (ha : AngularContraction)
    (hc : CenteredTail) (hg : BetaGrowth) (hs : SuperlinearLoss)
    (hD : 1 ≤ D) (hp : 1 ≤ p) (hp' : p ≠ ∞) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ≥0, 1 ≤ t →
      MemLp (maxIncrement 0 t D) p (joint hπ) ∧
      MemLp (fun ξ => H 0 0 ξ - H (-t) 0 ξ) p (joint hπ) ∧
      lpNorm (maxIncrement 0 t D) p (joint hπ) +
        lpNorm (fun ξ => H 0 0 ξ - H (-t) 0 ξ) p (joint hπ) ≤ C*beta t := by
  obtain ⟨A,hA,hw⟩ := window_moments hπ ha hc hg hs hD hp hp'
  obtain ⟨C,r,hC,_,h⟩ := temporal_tail hπ ha hc hg hs
  obtain ⟨K,hK,hn⟩ := norms_of_exponential (μ := joint hπ) hp hp' hC r
  refine ⟨A+K,add_pos hA hK,?_⟩
  intro t ht
  have h₁ := (hw t ht).comp (state_law hπ 0)
  have h₂ := hn (beta_pos t) ((measurable_H 0 0).sub (measurable_H (-t) 0)) (h t ht)
  rw [add_mul]
  exact ⟨h₁.finite,h₂.finite,add_le_add h₁.bound h₂.bound⟩

end
end KPZ.Fields
