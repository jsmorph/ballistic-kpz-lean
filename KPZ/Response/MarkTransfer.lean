module

public import KPZ.Response.MarkLaw

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

namespace Marks

open scoped ENNReal

variable {t : ℝ≥0} {x : ℤ}

def marksSum {M : Type*} [AddCommMonoid M] (x : ℤ) (F : Slices → M) (ω : Slice) :=
  ∑ k ∈ Finset.range (count x ω), F (splitAt x k ω)

@[fun_prop] theorem measurable_marksSum {M : Type*} [AddCommMonoid M] [MeasurableSpace M]
    [MeasurableAdd₂ M] (x : ℤ) {F : Slices → M} (hF : Measurable F) :
    Measurable (marksSum x F) := by
  let g := fun (n : ℕ) (ω : Slice) => ∑ k ∈ Finset.range n, F (splitAt x k ω)
  have hg : Measurable (Function.uncurry g) := by
    apply measurable_from_prod_countable_right
    intro n
    simp only [Function.uncurry,g]
    fun_prop
  exact hg.comp ((measurable_count _).prodMk measurable_id)

theorem integral_law {F : Slices → ℝ} (hF : Measurable F) (hi : Integrable F (law x t)) :
    (∫ p, F p ∂law x t) = ∫ ω, marksSum x F ω ∂clocks t := by
  let f := fun k : ℕ => {ω | k < count x ω}.indicator (fun ω => F (splitAt x k ω))
  have hf (k : ℕ) : Measurable (f k) :=
    (hF.comp (measurable_splitAt _ _)).indicator (index_measurable _ _)
  have hsum : ∑' k, ∫⁻ ω, ‖f k ω‖ₑ ∂clocks t ≠ ∞ := by
    have hh := hi.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_eNorm,law,lintegral_sum_measure] at hh
    simp_rw [lintegral_map hF.eNorm (measurable_splitAt _ _)] at hh
    unfold f
    simpa only [eNorm_indicator_eq_indicator_eNorm,lintegral_indicator (index_measurable _ _)]
      using hh.ne
  have he : marksSum x F = fun ω => ∑' k, f k ω := by
    funext ω
    rw [marksSum,tsum_eq_sum (s := Finset.range (count x ω))]
    · apply Finset.sum_congr rfl
      intro k hk
      exact Eq.symm (Set.indicator_of_mem (s := {ω | k < count x ω})
        (a := ω) (Finset.mem_range.mp hk) (fun u => F (splitAt x k u)))
    · intro k hk
      exact Set.indicator_of_notMem (mt Finset.mem_range.mpr hk) _
  rw [he,law,integral_sum_measure hi, integral_tsum
    (fun k => (hf k).aestronglyMeasurable) hsum]
  refine tsum_congr fun k => ?_
  rw [integral_map (measurable_splitAt _ _).aemeasurable hF.aestronglyMeasurable]
  exact (integral_indicator (index_measurable x k)).symm

theorem transfer {F : ℤ → Slices → ℝ} (hF : ∀ x, Measurable (F x))
    (hi : ∫⁻ ω, ∑' x, marksSum x (fun p => ‖F x p‖ₑ) ω ∂clocks t < ∞) :
    Integrable (fun p => ∑' x, F x p) (law 0 t) ∧
    (∫ p, ∑' x, F x p ∂law 0 t) = ∫ ω, ∑' x, marksSum x (F x) ω ∂clocks t := by
  have hfin : ∑' x, ∫⁻ p, ‖F x p‖ₑ ∂law 0 t < ∞ := by
    rw [lintegral_tsum (f := fun x => marksSum x (fun p => ‖F x p‖ₑ))
      (fun x => (measurable_marksSum x (hF x).eNorm).aemeasurable)] at hi
    refine lt_of_eq_of_lt (tsum_congr fun x => ?_) hi
    rw [law_eq 0 x,lintegral_law _ _ (F := fun p => ‖F x p‖ₑ) (hF x).eNorm]
    rfl
  have hb : ∑' x, ∫⁻ ω, ‖marksSum x (F x) ω‖ₑ ∂clocks t < ∞ := by
    rw [← lintegral_tsum (f := fun x ω => ‖marksSum x (F x) ω‖ₑ)
      (fun x => (measurable_marksSum x (hF x)).eNorm.aemeasurable)]
    exact lt_of_le_of_lt (lintegral_mono fun ω => tsum_le_tsum fun x => eNorm_sum_le _ _) hi
  refine ⟨⟨(Measurable.tsum hF).aestronglyMeasurable,?_⟩,?_⟩
  · rw [hasFiniteIntegral_iff_eNorm]
    apply lt_of_le_of_lt (lintegral_mono fun _ => eNorm_tsum_le_tsum_eNorm)
    rw [lintegral_tsum (f := fun x p => ‖F x p‖ₑ) (fun x => (hF x).eNorm.aemeasurable)]
    exact hfin
  · rw [integral_tsum (fun x => (hF x).aestronglyMeasurable) hfin.ne,
      integral_tsum (fun x => (measurable_marksSum x (hF x)).aestronglyMeasurable) hb.ne]
    refine tsum_congr fun x => ?_
    have hi' : Integrable (F x) (law 0 t) :=
      ⟨(hF x).aestronglyMeasurable, (hasFiniteIntegral_iff_eNorm.mpr
        ((le_tsum _ x).trans_lt hfin))⟩
    rw [law_eq 0 x] at hi' ⊢
    exact integral_law (hF x) hi'

end Marks

end Response

end
end KPZ
