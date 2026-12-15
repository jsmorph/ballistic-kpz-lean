module

public import KPZ.Reference.Deviation

@[expose] public section

namespace KPZ.Reference

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability

open Profiles KPZDirectedLandscape Intrinsic Drift Geodesics Set

variable {σ : LineLaw} {Q : FieldLaw} {τ : Time} {p : ℝ} {ε : ℝ}

open Comparison.Endpoint

theorem mean_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {a b K : ℝ}
    (hi : Integrable X μ)
    (he : Response.NormBound μ (fun w => max (|X w-b|-a) 0) 1 K) :
    |(∫ w, X w ∂μ)-b| ≤ a+K := by
  let g (w : Ω) := max (|X w-b|-a) 0
  have hg : Integrable g μ := he.finite.integrable le_rfl
  have hx := hi.sub (integrable_const b)
  have hh : (∫ w, |X w-b| ∂μ) ≤ ∫ w, a+g w ∂μ := by
    apply integral_mono hx.abs ((integrable_const _).add hg)
    intro w
    exact sub_le_iff_le_add'.mp (le_max_left _ _)
  rw [integral_add (integrable_const _) hg,integral_const,probReal_univ,one_smul] at hh
  have he' := hh.trans (add_le_add_right
    (show (∫ w, g w ∂μ) ≤ K from (le_abs_self _).trans (he.mean le_rfl)) a)
  have ht := (abs_integral_le_integral_abs (f := fun w => X w-b) (μ := μ)).trans he'
  rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul] at ht
  exact ht

theorem current (hb : Brownian.Law σ 2) (hs : Flat.Growth σ)
    (hQ : Laws.Limit Q) (hc : Coercivity Q) (hq : QuadraticShape Q)
    (ha : Approximation Q) :
    LinearCurrent σ Q (fun p => p^2/4) := by
  have hj := mean_linear hb hs hQ hc hq ha
  have he (p : ℝ) : TiltLaw.mean σ Q p unitTime = p^2/4 := by
    apply rate_eq_of_bounds
    intro δ hδ hδ'
    obtain ⟨C,r,hC,h⟩ := deviation hb hs hQ hc hq p hδ hδ'
    obtain ⟨K,hK,hb'⟩ := Fields.norms_of_exponential (μ := (σ.prod Q : Measure Pair))
      (p := 1) le_rfl (by simp) hC r
    apply rate_bound (K := K)
    intro τ
    rw [← hj τ p]
    have hl := current_bound hb hs hQ hc hq
    obtain ⟨_,_,hu⟩ := Jump.normalized_norms hl |p|.toNNReal τ.val.toNNReal
      (q := 1) le_rfl (by simp)
    have hi := (hu τ (le_coe_toNNReal _) 0 _
      (linearDrift_lipschitz (Real.le_coe_toNNReal _))).finite.integrable le_rfl
    apply mean_bound hi
    have hh := canonicalHeight_pos τ
    apply hb' hh (by fun_prop)
    intro u hu
    apply le_trans _ (h τ u hu)
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro w hw hw'
    rw [mem_ofPred_eq] at hw
    apply hw.not_ge
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_iff_le_add'.mpr hw') (by positivity)
  intro τ p
  exact (hj τ p).trans (congrArg (τ.val * ·) (he p))

theorem normalized (hb : Brownian.Law σ 2) (hs : Flat.Growth σ)
    (hQ : Laws.Limit Q) (hc : Coercivity Q) (hq : QuadraticShape Q)
    (ha : Approximation Q) : Normalized σ Q :=
  ⟨hb,hQ,hc,hq,ha.stationary hb hs hQ hc,current hb hs hQ hc hq ha,current_bound hb hs hQ hc hq⟩

end
end KPZ.Reference
