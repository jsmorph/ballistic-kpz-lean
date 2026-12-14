module

public import KPZ.Mean
public import Mathlib.Probability.Independence.Basic

@[expose] public section

namespace KPZ

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
noncomputable section

variable {A B : Box}

theorem split_historyLaw (h : Disjoint A B) (t : ℝ≥0) :
    MeasurePreserving (fun r => (restrict A r, restrict B r))
      (historyLaw (A ∪ B) t) ((historyLaw A t).prod (historyLaw B t)) := by
  refine ⟨.of_discrete,Measure.ext_of_lintegral _ fun f hf => ?_⟩
  rw [lintegral_map hf .of_discrete,lintegral_prod _ hf.aemeasurable]
  simp_rw [history_integral B t]
  rw [lintegral_tsum (fun _ => Measurable.of_discrete.aemeasurable)]
  simp_rw [lintegral_const_mul _ Measurable.of_discrete,history_integral A t,
    ← ENNReal.tsum_mul_left]
  rw [tsum_comm,double_sum,history_integral]
  refine tsum_congr fun n => ?_
  rw [words_sum_disjoint h n (fun r s => f (r,s)),Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [nsmul_eq_mul,← mul_assoc,Finset.card_union_of_disjoint h,Nat.add_comm A.card,
    weight_split _ _ _ (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
  ac_rfl

theorem split_clocks (h : Disjoint A B) (t : ℝ≥0) :
    MeasurePreserving (fun ω : Slice => (ω A,ω B)) (clocks t)
      ((historyLaw A t).prod (historyLaw B t)) := by
  refine ⟨by fun_prop,?_⟩
  rw [← ((split_historyLaw h t).comp (clocks_in t _)).map_eq]
  apply Measure.map_congr
  filter_upwards [clocks_consistent t] with ω hc
  exact Prod.ext (hc _ _ Finset.subset_union_left).symm (hc _ _ Finset.subset_union_right).symm

theorem clocks_indep (h : Disjoint A B) (t : ℝ≥0) :
    IndepFun (fun ω : Slice => ω A) (fun ω : Slice => ω B) (clocks t) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply A).aemeasurable
    (measurable_pi_apply B).aemeasurable,(clocks_in t A).map_eq,(clocks_in t B).map_eq]
  exact (split_clocks h t).map_eq

theorem clocks_iIndep {ι : Type*} (D : ι → Box) (h : Pairwise (fun i j => Disjoint (D i) (D j))) (t : ℝ≥0) :
    iIndepFun (fun i (ω : Slice) => ω (D i)) (clocks t) := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S F hF
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    let U := S.biUnion D
    let T : Set History := {r | ∀ j ∈ S, restrict (D j) r ∈ F j}
    have hd : Disjoint (D i) U := (Finset.disjoint_biUnion_right _ _ _).mpr
      fun j hj => h (by rintro rfl; exact hi hj)
    have he : (⋂ j ∈ S, (fun ω : Slice => ω (D j)) ⁻¹' F j) =ᵐ[clocks t]
        (fun ω : Slice => ω U) ⁻¹' T := by
      filter_upwards [clocks_consistent t] with ω hc
      simp only [Set.mem_iInter,Set.mem_preimage,T,Set.mem_ofPred_eq]
      exact forall_congr' fun j => forall_congr' fun hj =>
        by rw [hc (D j) _ (Finset.subset_biUnion_of_mem D hj)]
    rw [Finset.prod_insert hi,← ih (fun j hj => hF j (Finset.mem_insert_of_mem hj)),Finset.set_biInter_insert,
      measure_congr (EventuallyEqSet.inter EventuallyEqSet.rfl he),measure_congr he]
    exact (clocks_indep hd t).measure_inter_preimage_eq_mul _ _ (hF i (Finset.mem_insert_self _ _)) .of_discrete

theorem sites_iIndep (t : ℝ≥0) :
    iIndepFun (fun x (ω : Slice) => best (ω {x}) x) (clocks t) := by
  have h := clocks_iIndep (fun x : ℤ => {x}) (fun _ _ h => Finset.disjoint_singleton.mpr h) t
  exact h.comp (fun x r => best r x) fun _ => .of_discrete

end
end KPZ
