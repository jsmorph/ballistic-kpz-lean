module

public import KPZ.GridPart

@[expose] public section

namespace KPZ

open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal Witness
noncomputable section

variable {n : ℕ}

def observe (D : Fin n → Box) (ω : Fin n → Slice) : Fin n → History :=
  fun i => ω i (D i)

@[fun_prop] theorem measurable_observe (D : Fin n → Box) : Measurable (observe D) := by
  unfold observe
  fun_prop

theorem grid_indep {A B : Fin n → Box} (h : ∀ i, Disjoint (A i) (B i)) (τ : ℝ≥0) :
    IndepFun (observe A) (observe B) (grid τ n) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_observe A).aemeasurable
    (measurable_observe B).aemeasurable]
  unfold observe
  rw [(grid_boxes τ A).map_eq,(grid_boxes τ B).map_eq]
  exact ((measurePreserving_arrowProdEquivProdArrow History History (Fin n)
    (fun i => historyLaw (A i) τ) (fun i => historyLaw (B i) τ)).comp
      (measurePreserving_pi (fun _ => clocks τ) _ (fun i => split_clocks (h i) τ))).map_eq

theorem grid_iIndep {ι : Type*} (D : ι → Fin n → Box)
    (h : Pairwise (fun i j => ∀ k, Disjoint (D i k) (D j k))) (τ : ℝ≥0) :
    iIndepFun (fun i => observe (D i)) (grid τ n) := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S F hF
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    let U := fun k => S.biUnion (fun j => D j k)
    let T := {r : Fin n → History | ∀ j ∈ S, (fun k => restrict (D j k) (r k)) ∈ F j}
    have hd : ∀ k, Disjoint (D i k) (U k) := fun k =>
      (Finset.disjoint_biUnion_right _ _ _).mpr
        fun j hj => h (by rintro rfl; exact hi hj) k
    have he : (⋂ j ∈ S, (observe (D j)) ⁻¹' F j) =ᵐ[grid τ n] (observe U) ⁻¹' T := by
      filter_upwards [grid_consistent τ n] with ω hc
      simp only [Set.mem_iInter,Set.mem_preimage,T,Set.mem_ofPred_eq]
      refine forall_congr' fun j => forall_congr' fun hj => ?_
      have ha : (fun k => restrict (D j k) (observe U ω k)) = observe (D j) ω :=
        funext fun k => hc k _ _ (Finset.subset_biUnion_of_mem (fun j => D j k) hj)
      rw [ha]
    rw [Finset.prod_insert hi,← ih (fun j hj => hF j (Finset.mem_insert_of_mem hj)),
      Finset.set_biInter_insert,measure_congr (EventuallyEqSet.inter EventuallyEqSet.rfl he),
      measure_congr he]
    exact (grid_indep hd τ).measure_inter_preimage_eq_mul _ _ (hF i (Finset.mem_insert_self _ _))
      .of_discrete

theorem independent_misses {Ω ι X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : ι → Ω → X} (hi : iIndepFun f μ)
    (hm : ∀ i, Measurable (f i)) (A : ι → Set X) (ha : ∀ i, MeasurableSet (A i))
    (S : Finset ι) :
    μ.real {ω | ∀ i ∈ S, f i ω ∉ A i} = ∏ i ∈ S, (1-μ.real {ω | f i ω ∈ A i}) := by
  have he : {ω | ∀ i ∈ S, f i ω ∉ A i} = ⋂ i ∈ S, f i ⁻¹' (A i)ᶜ := by ext; simp
  rw [he,Measure.real,iIndepFun_iff_measure_inter_preimage_eq_mul.mp hi S
    (sets := fun i => (A i)ᶜ) (fun i _ => (ha i).compl),ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Set.preimage_compl]
  exact probReal_compl_eq_one_sub (hm i (ha i))

end
end KPZ
