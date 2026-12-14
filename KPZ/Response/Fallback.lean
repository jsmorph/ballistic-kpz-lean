module

public import KPZ.Response.NormBound

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y U : Ω → ℝ}
  {p : ℝ≥0∞} {A B T H δ q : ℝ}

theorem NormBound.mono_ae (h : NormBound μ Y p A) (hm : AEStronglyMeasurable X μ)
    (he : ∀ᵐ ω ∂μ, |X ω| ≤ |Y ω|) : NormBound μ X p A := by
  have h' : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ ‖Y ω‖ := by simpa only [Real.norm_eq_abs] using he
  refine ⟨h.finite.mono hm h',?_⟩
  rw [← toReal_eLpNorm]
  apply (ENNReal.toReal_mono h.finite.eLpNorm_ne_top (eLpNorm_mono_ae hm h')).trans
  rw [toReal_eLpNorm]
  exact h.bound

theorem NormBound.abs (h : NormBound μ X p A) : NormBound μ (fun ω => |X ω|) p A := by
  simp only [← Real.norm_eq_abs]
  refine ⟨h.finite.norm,?_⟩
  rw [← toReal_eLpNorm,eLpNorm_norm X h.finite.aestronglyMeasurable,toReal_eLpNorm]
  exact h.bound

theorem NormBound.const_mul (h : NormBound μ X p A) {c : ℝ} (hc : 0 ≤ c) :
    NormBound μ (fun ω => c * X ω) p (c*A) := by
  change NormBound μ (c • X) p (c*A)
  refine ⟨h.finite.const_smul _,?_⟩
  rw [lpNorm_const_smul,coe_nnNorm,Real.norm_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left h.bound hc

theorem NormBound.abs_rpow (h : NormBound μ X (p * ENNReal.ofReal q) A) (hq : 0 < q) :
    NormBound μ (fun ω => |X ω| ^ q) p (A^q) := by
  simp only [← Real.norm_eq_abs]
  refine ⟨?_,?_⟩
  · rw [memLp_iff,eLpNorm_norm_rpow X h.finite.aestronglyMeasurable hq]
    exact ENNReal.rpow_lt_top_of_nonneg hq.le h.finite.eLpNorm_ne_top
  · rw [← toReal_eLpNorm,eLpNorm_norm_rpow X h.finite.aestronglyMeasurable hq,
      ← ENNReal.toReal_rpow,toReal_eLpNorm]
    exact Real.rpow_le_rpow lpNorm_nonneg h.bound hq.le

private theorem fallback_bound {x y u : ℝ} (hT : 0 ≤ T) (hH : 0 < H) (hq : 0 < q)
    (h₁ : -T ≤ u) (h₂ : u ≤ x) (h₃ : y ≤ max (-H) u) :
    |x-u| ≤ |x-y| + T/H^q * |y|^q := by
  rw [abs_of_nonneg (sub_nonneg.mpr h₂)]
  rcases le_max_iff.mp h₃ with hy|hy
  · have he : H ≤ |y| := by linarith [neg_le_abs y]
    have h₄ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hH.le he hq.le)
      (show 0 ≤ T / H^q by positivity)
    rw [div_mul_cancel₀ _ (by positivity)] at h₄
    linarith [le_abs_self (x-y)]
  · exact le_add_of_le_of_nonneg ((sub_le_sub le_rfl hy).trans (le_abs_self _)) (by positivity)

/-- The restricted gain `Y` has a deterministic option `-H`.  A second restriction
`U` that admits every localized path only needs the coarse lower bound `-T`. -/
theorem error_of_fallback (hp : 1 ≤ p) (hq : 0 < q) (hT : 0 ≤ T) (hH : 0 < H)
    (he : NormBound μ (X-Y) p δ) (hy : NormBound μ Y (p * ENNReal.ofReal q) B)
    (hu : AEStronglyMeasurable U μ)
    (hc : ∀ᵐ ω ∂μ, -T ≤ U ω ∧ U ω ≤ X ω ∧ Y ω ≤ max (-H) (U ω)) :
    NormBound μ (X-U) p (δ + T*(B/H)^q) := by
  have hx : AEStronglyMeasurable X μ := by
    simpa only [sub_add_cancel] using he.finite.aestronglyMeasurable.add
      hy.finite.aestronglyMeasurable
  have hb := he.abs.add
    ((hy.abs_rpow hq).const_mul (by positivity : 0 ≤ T/H^q)) hp
  rw [Real.div_rpow hy.nonneg hH.le,show T*(B^q/H^q) = T/H^q * B^q by ring]
  apply hb.mono_ae (hx.sub hu)
  filter_upwards [hc] with ω hω
  exact (fallback_bound hT hH hq hω.1 hω.2.1 hω.2.2).trans (le_abs_self _)

end Response

end
end KPZ
