module

public import KPZ.Response.PoissonHarris
public import KPZ.Independence

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

namespace Harris

open ProbabilityTheory

variable {F G : History → ℝ} {B : Box} {t : ℝ≥0}

theorem Test.bounded_mul (hF : Test F) (hi : Integrable G (historyLaw B t)) :
    Integrable (fun r => F r * G r) (historyLaw B t) :=
  hi.bdd_mul Measurable.of_discrete.aestronglyMeasurable (c := 1)
    (ae_of_all _ fun r => by rw [Real.norm_of_nonneg (hF r).1]; exact (hF r).2)

theorem positive_integrable (hF : Test F) (hi : Increasing F)
    (hG : Integrable G (historyLaw B t)) (hn : ∀ r, 0 ≤ G r) (hj : Increasing G) :
    (∫ r, F r ∂historyLaw B t) * (∫ r, G r ∂historyLaw B t) ≤
      ∫ r, F r * G r ∂historyLaw B t := by
  let μ := historyLaw B t
  let H (n : ℕ) (r : History) := min (G r) (n:ℝ)
  have hx (n : ℕ) (r : History) : ‖H n r‖ ≤ G r := by
    rw [Real.norm_of_nonneg (le_min (hn r) (Nat.cast_nonneg _))]
    exact min_le_left _ _
  have ht : Tendsto (fun n => ∫ r, H n r ∂μ) atTop (𝓝 (∫ r, G r ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence G
      (fun _ => Measurable.of_discrete.aestronglyMeasurable) hG (fun n => ae_of_all _ (hx n))
    filter_upwards with r
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (G r)] with n h
    exact min_eq_left h
  apply le_of_tendsto (ht.const_mul _)
  filter_upwards [eventually_gt_atTop 0] with n h
  have hp : 0 < (n:ℝ) := by exact_mod_cast h
  have hH : Test (fun r => H n r / n) :=
    fun r => ⟨div_nonneg (le_min (hn r) hp.le) hp.le,(div_le_one hp).mpr (min_le_right ..)⟩
  have ha := positive B t hF hH hi (fun _ _ h => div_le_div_of_nonneg_right
    (min_le_min (hj h) le_rfl) hp.le)
  simp_rw [← mul_div_assoc,integral_div] at ha
  rw [← mul_div_assoc,div_le_div_iff_of_pos_right hp] at ha
  refine ha.trans (integral_mono (hF.bounded_mul
    (hG.mono' Measurable.of_discrete.aestronglyMeasurable (ae_of_all _ (hx n))))
    (hF.bounded_mul hG) (fun r => mul_le_mul_of_nonneg_left (min_le_left _ _) (hF r).1))

theorem separated {A D : Box} (ha : A ⊆ B) (hd : D ⊆ B) (h : Disjoint A D) (t : ℝ≥0) :
    IndepFun (restrict A) (restrict D) (historyLaw B t) := by
  have hp : MeasurePreserving _ (historyLaw B t) (historyLaw (A ∪ D) t) :=
    ⟨(show Measurable (restrict (A ∪ D)) from .of_discrete),
      restrict_historyLaw (Finset.union_subset ha hd) t⟩
  rw [indepFun_iff_map_prod_eq_prod_map_map Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable,restrict_historyLaw ha,restrict_historyLaw hd]
  have he := (split_historyLaw h t).comp hp
  simpa [Function.comp_def,restrict_restrict Finset.subset_union_left,
    restrict_restrict Finset.subset_union_right] using he.map_eq

end Harris

end Response

end
end KPZ
