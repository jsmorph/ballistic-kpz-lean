module

public import KPZ.Response.MarkSplit

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section

namespace Response

namespace Marks

open scoped ENNReal

def law (x : ℤ) (t : ℝ≥0) : Measure Slices :=
  Measure.sum fun k => ((clocks t).restrict {ω | k < count x ω}).map (splitAt x k)

theorem index_measurable (x : ℤ) (k : ℕ) : MeasurableSet {ω | k < count x ω} :=
  measurableSet_lt measurable_const (measurable_count x)

theorem lintegral_law (x : ℤ) (t : ℝ≥0) {F : Slices → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F p ∂law x t =
      ∫⁻ ω, ∑ k ∈ Finset.range (count x ω), F (splitAt x k ω) ∂clocks t := by
  rw [law,lintegral_sum_measure]
  simp_rw [lintegral_map hF (measurable_splitAt _ _), ← lintegral_indicator (index_measurable x _)]
  rw [← lintegral_tsum (f := fun k => {ω | k < count x ω}.indicator
      (fun ω => F (splitAt x k ω))) (fun k =>
    ((hF.comp (measurable_splitAt x k)).indicator (index_measurable x k)).aemeasurable)]
  apply lintegral_congr
  intro ω
  rw [tsum_eq_sum (s := Finset.range (count x ω))]
  · exact Finset.sum_congr rfl fun _ hk => Set.indicator_of_mem (Finset.mem_range.mp hk) _
  · intro k hk
    exact Set.indicator_of_notMem (mt Finset.mem_range.mpr hk) _

theorem lintegral_box {x : ℤ} {B : Box} (hx : x ∈ B) (t : ℝ≥0) (F : Pair → ℝ≥0∞) :
    ∫⁻ p, F (atBox B p) ∂law x t =
      ∫⁻ r, total x F r ∂historyLaw B t := by
  rw [lintegral_law x t (F := fun p => F (atBox B p)) (Measurable.of_discrete.comp (measurable_atBox B)),
    ← (clocks_in t B).lintegral_comp (f := total x F) .of_discrete]
  apply lintegral_congr_ae
  filter_upwards [clocks_consistent t] with ω h
  simp only [count_eq h hx,splitAt_self h hx,total]

theorem mass (x : ℤ) (t : ℝ≥0) : law x t Set.univ = t := by
  rw [← lintegral_one,lintegral_box (Finset.mem_singleton_self x) t (fun _ => 1),
    history_integral, ← ENNReal.ofReal_coe_nnreal, ← (poisson_first_moment t).2,
    ofReal_integral_eq_lintegral_ofReal (poisson_first_moment t).1
      (Eventually.of_forall fun _ => Nat.cast_nonneg _),
    ProbabilityTheory.poissonMeasure,lintegral_sum_measure]
  have h (n : ℕ) : (List.replicate n x).count x = n := by
    induction n with
    | zero => simp
    | succ n ih => simp [List.replicate_succ,ih]
  simp [singleton_history,total,cuts_length,h,weight,lintegral_smul_measure]

instance (x : ℤ) (t : ℝ≥0) : IsFiniteMeasure (law x t) :=
  ⟨by rw [mass]; exact ENNReal.coe_lt_top⟩

theorem ae_law {x : ℤ} {t : ℝ≥0} {P : Slices → Prop}
    (hm : MeasurableSet {p | P p})
    (hP : ∀ᵐ ω ∂clocks t, ∀ k < count x ω, P (splitAt x k ω)) :
    ∀ᵐ p ∂law x t, P p := by
  rw [ae_iff]
  change law x t {p | P p}ᶜ = 0
  rw [← lintegral_indicator_one hm.compl,lintegral_law x t
    (F := {p | P p}ᶜ.indicator 1) (measurable_const.indicator hm.compl)]
  rw [← lintegral_zero (μ := clocks t)]
  apply lintegral_congr_ae
  filter_upwards [hP] with ω h
  apply Finset.sum_eq_zero
  intro k hk
  exact Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (h k (Finset.mem_range.mp hk))) _

def Coherent (p : Slices) := Consistent p.1 ∧ Consistent p.2

theorem measurable_coherent : MeasurableSet {p | Coherent p} := by
  have h : MeasurableSet {ω | Consistent ω} := by
    unfold Consistent
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun A => MeasurableSet.iInter fun B =>
      MeasurableSet.iInter fun _ => ?_
    exact measurableSet_eq_fun
      (Measurable.of_discrete.comp (measurable_pi_apply B)) (measurable_pi_apply A)
  exact (h.preimage measurable_fst).inter (h.preimage measurable_snd)

theorem ae_coherent (x : ℤ) (t : ℝ≥0) : ∀ᵐ p ∂law x t, Coherent p := by
  apply ae_law measurable_coherent
  filter_upwards [clocks_consistent t] with ω h k _
  exact splitAt_consistent h x k

theorem ext_views {μ ν : Measure Slices} [IsFiniteMeasure ν]
    (hμ : ∀ᵐ p ∂μ, Coherent p) (hν : ∀ᵐ p ∂ν, Coherent p)
    (he : ∀ A : Box, ∃ B : Box, A ⊆ B ∧ μ.map (atBox B) = ν.map (atBox B)) :
    μ = ν := by
  let pack : Slices → Box → Pair := fun p B => atBox B p
  let unpack : (Box → Pair) → Slices := fun p => (fun B => (p B).1, fun B => (p B).2)
  have hp : Measurable pack := Measurable.of_eval measurable_atBox
  have hu : Measurable unpack := by unfold unpack; fun_prop
  suffices heq : μ.map pack = ν.map pack by
    have h := congrArg (Measure.map unpack) heq
    rw [Measure.map_map hu hp, Measure.map_map hu hp,
        show unpack ∘ pack = id by rfl,Measure.map_id,Measure.map_id] at h
    exact h
  let P := fun J : Finset Box => (ν.map pack).map (J.restrict (π := fun _ => Pair))
  refine IsProjectiveLimit.unique ?_ (show IsProjectiveLimit _ P from fun _ => rfl)
  intro J
  obtain ⟨B,hB,h⟩ := he (J.biUnion id)
  let V : Pair → J → Pair := fun p i => view i.val p
  have hj : Measurable (J.restrict (π := fun _ => Pair)) := J.measurable_restrict
  have hpj (ρ : Measure Slices) (hc : ∀ᵐ p ∂ρ, Coherent p) :
      (ρ.map pack).map J.restrict = (ρ.map (atBox B)).map V := by
    rw [Measure.map_map hj hp, Measure.map_map .of_discrete (measurable_atBox B)]
    apply Measure.map_congr
    filter_upwards [hc] with p hco
    funext i
    have hi := (Finset.subset_biUnion_of_mem id i.property).trans hB
    exact Prod.ext (hco.1 _ _ hi).symm (hco.2 _ _ hi).symm
  exact (hpj μ hμ).trans ((congrArg (Measure.map V) h).trans (hpj ν hν).symm)

theorem law_eq (x y : ℤ) (t : ℝ≥0) : law x t = law y t := by
  refine ext_views (ae_coherent x t) (ae_coherent y t) fun A => ?_
  let B := insert x (insert y A)
  have hx : x ∈ B := by simp [B]
  have hy : y ∈ B := by simp [B]
  refine ⟨B,by unfold B; exact (Finset.subset_insert _ _).trans (Finset.subset_insert _ _),?_⟩
  apply Measure.ext_of_lintegral
  intro F hF
  rw [lintegral_map hF (measurable_atBox B),lintegral_map hF (measurable_atBox B),
    lintegral_box hx,lintegral_box hy,history_integral,history_integral]
  simp_rw [words_total hx hy]

end Marks

end Response

end
end KPZ
