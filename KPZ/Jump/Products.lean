module

public import KPZ.Jump.Pin

@[expose] public section

namespace KPZ.Jump

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Comparison.Endpoint Set
open ProbabilityTheory Spatial

variable {F : Passage} {ν : FieldLaw} {σ : LineLaw} {τ : Time} {w : Pair} {f g : Line}
  {a b c d e l p q r s t u v x y z α β δ ε η : ℝ}
  {B C D H K L M N Q R U X Y Z : ℝ} {A T V : ℝ≥0} {i j n m k : ℕ}

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {μ : Measure Ω} {μ' : Measure Ξ} {φ ψ : Ω → ℝ} {ι : Type}

structure Test (B : ℝ) (φ : Ω → ℝ) : Prop where
  measurable : Measurable φ
  bound : ∀ x, |φ x| ≤ B

theorem Test.comp (h : Test B φ) {f : Ξ → Ω} (hf : Measurable f) :
    Test B (φ ∘ f) := ⟨h.measurable.comp hf,fun _ => h.bound _⟩

theorem Test.integrable (h : Test B φ) (μ : Measure Ω) [IsFiniteMeasure μ] :
    Integrable φ μ :=
  .of_bound h.measurable.aestronglyMeasurable B (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs];exact h.bound x)

theorem Test.mean (h : Test B φ) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    |∫ x, φ x ∂μ| ≤ B := by
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]; exact h.bound x) |>.trans (by simp)

theorem bound_prod (hB : 0 ≤ B) {f : ι → ℝ} (hf : ∀ i, |f i| ≤ B) (S : Finset ι) :
    |∏ i ∈ S, f i| ≤ B^S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,pow_succ',abs_mul]
    exact mul_le_mul (hf _) ih (abs_nonneg _) hB

theorem prod_change (hB : 1 ≤ B) (hε : 0 ≤ ε) {f g : ι → ℝ}
    (hf : ∀ i, |f i| ≤ B) (hg : ∀ i, |g i| ≤ B) (he : ∀ i, |f i-g i| ≤ ε)
    (S : Finset ι) :
    |(∏ i ∈ S, f i) - (∏ i ∈ S, g i)| ≤ S.card*B^S.card*ε := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hB' := zero_le_one.trans hB
    have hx := mul_le_mul (hf i) ih (abs_nonneg _) hB'
    have hy := mul_le_mul (bound_prod hB' hg S) (he i) (abs_nonneg _) (by positivity)
    have hz := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left
      (show 0 ≤ B^S.card by positivity) hB) hε
    rw [← abs_mul] at hx hy
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.card_insert_of_notMem hi,
      Nat.cast_add,Nat.cast_one,pow_succ',show f i*(∏ j ∈ S,f j)-g i*(∏ j ∈ S,g j) =
        f i*((∏ j ∈ S,f j)-(∏ j ∈ S,g j))+(∏ j ∈ S,g j)*(f i-g i) by ring]
    exact (abs_add_le _ _).trans ((add_le_add hx hy).trans (by linarith only [hz]))

theorem Test.product [Fintype ι] (hB : 0 ≤ B) {f : ι → Ω → ℝ} (hf : ∀ i, Test B (f i)) :
    Test (B^Fintype.card ι) (fun w => ∏ i, f i w) :=
  ⟨Finset.measurable_prod _ (fun i _ => (hf i).measurable),
    fun w => bound_prod hB (fun i => (hf i).bound w) _⟩

theorem mean_map {f : Ω → Ξ} (hf : MeasurePreserving f μ μ')
    {G : Ξ → ℝ} (hG : Measurable G) :
    (∫ x, G (f x) ∂μ) = ∫ y, G y ∂μ' := by
  rw [← hf.map_eq,integral_map hf.measurable.aemeasurable hG.aestronglyMeasurable]

variable [Fintype ι] {P : ProbabilityMeasure (Spatial.Family ι)}
  {a₀ b₀ : ι → ℝ}

theorem independent_product (h : Brownian.Law σ V)
    (hab : ∀ i, a₀ i ≤ b₀ i) (hs : Pairwise fun i j => b₀ i ≤ a₀ j ∨ b₀ j ≤ a₀ i)
    (hP : MeasurePreserving Prod.snd (P : Measure (Spatial.Family ι))
      (Measure.pi fun _ => (ν : Measure Passage)))
    (hB : 0 ≤ B) {G : ι → Pair → ℝ} (hG : ∀ i, Test B (G i)) :
    (∫ w, ∏ i, G i (pin (a₀ i) (b₀ i) w.1,w.2.2 i) ∂(σ.prod P : Measure (Line × Spatial.Family ι))) =
      ∏ i, ∫ w, G i (pin (a₀ i) (b₀ i) w.1,w.2) ∂(σ.prod ν : Measure Pair) := by
  let U (i : ι) (f : Line) := ∫ F, G i (f,F) ∂(ν : Measure Passage)
  have hU (i) : Measurable (U i) := (hG i).measurable.stronglyMeasurable.integral_prod_right'.measurable
  have hi := (independent h hab hs).comp U hU
  have h₁ (i) : Test B (fun w : Line × Spatial.Family ι =>
      G i (pin (a₀ i) (b₀ i) w.1,w.2.2 i)) :=
    (hG i).comp (((measurable_pin _ _).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)))
  rw [ProbabilityMeasure.toMeasure_prod,integral_prod _ ((Test.product hB h₁).integrable _)]
  refine Eq.trans ?_ ((hi.integral_fun_prod_eq_prod_integral
    (fun i => ((hU i).comp (measurable_pin _ _)).aestronglyMeasurable)).trans ?_)
  · apply integral_congr_ae
    filter_upwards with f
    have he (i) : Measurable (fun v : ι → Passage => G i (pin (a₀ i) (b₀ i) f,v i)) :=
      (hG i).measurable.comp (measurable_const.prodMk (measurable_pi_apply _))
    exact (mean_map hP (Finset.measurable_prod _ (fun i _ => he i))).trans
      (integral_fintype_prod_eq_prod (fun i F => G i (pin (a₀ i) (b₀ i) f,F)))
  refine Fintype.prod_congr _ _ fun i => ?_
  have h₂ : Test B (fun w : Pair => G i (pin (a₀ i) (b₀ i) w.1,w.2)) :=
    (hG i).comp (((measurable_pin _ _).comp measurable_fst).prodMk measurable_snd)
  rw [ProbabilityMeasure.toMeasure_prod,integral_prod _ (h₂.integrable _)]
  rfl

end
end KPZ.Jump
