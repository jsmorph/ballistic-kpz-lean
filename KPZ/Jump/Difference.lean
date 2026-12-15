module

public import KPZ.Jump.Products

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

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {φ ψ : Ω → ℝ} {P : Ω → Prop} {ι : Type} [Fintype ι]

theorem Test.difference (hφ : Test B φ) (hψ : Test B ψ)
    (hB : 0 ≤ B) (h : Except μ δ P) (he : ∀ w, P w → φ w = ψ w) :
    |(∫ x, φ x ∂μ) - ∫ x, ψ x ∂μ| ≤ 2*B*δ := by
  let S := {w | φ w ≠ ψ w}
  have hm : MeasurableSet S := (measurableSet_eq_fun hφ.measurable hψ.measurable).compl
  have hp : μ.real S ≤ δ := le_trans
    (measureReal_mono (fun x => mt (he x)) (measure_ne_top _ _)) h
  have hi : (fun x => φ x-ψ x) = S.indicator (fun x => φ x-ψ x) := by
    funext x
    by_cases hx : φ x = ψ x
    · simp [S,hx]
    exact (indicator_of_mem (show x ∈ S from hx) (fun x => φ x-ψ x)).symm
  rw [← integral_sub (hφ.integrable _) (hψ.integrable _),hi,integral_indicator hm,← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) ?_).trans
    (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 2*B))
  intro x _
  rw [Real.norm_eq_abs,two_mul]
  exact (abs_sub _ _).trans (add_le_add (hφ.bound x) (hψ.bound x))

def cost (B : ℝ) (m : ℕ) : ℝ := 2*(1+m*B)*B^m

theorem cost_pos (hB : 0 < B) (m : ℕ) : 0 < cost B m := by unfold cost;positivity

theorem compare_products (hB : 1 ≤ B)
    {f g : ι → Ω → ℝ} (hf : ∀ i, Test B (f i)) (hg : ∀ i, Test B (g i))
    (h : Except μ δ P) (he : ∀ w, P w → ∀ i, f i w = g i w)
    (hi : (∫ w, ∏ i, g i w ∂μ) = ∏ i, ∫ w, g i w ∂μ) :
    |(∫ w, ∏ i, f i w ∂μ) - ∏ i, ∫ w, f i w ∂μ| ≤ cost B (Fintype.card ι)*δ := by
  have hb := zero_le_one.trans hB
  have hd := measureReal_nonneg.trans h
  have h₁ := (Test.product hb hf).difference (Test.product hb hg) (by positivity)
    h (fun w hw => Fintype.prod_congr _ _ (he w hw))
  have h₂ := prod_change hB (by positivity : 0 ≤ 2*B*δ)
    (fun i => (hf i).mean μ) (fun i => (hg i).mean μ)
    (fun i => (hf i).difference (hg i) hb h (fun w hw => he w hw i)) Finset.univ
  rw [hi] at h₁
  rw [Finset.card_univ] at h₂
  refine le_trans (abs_sub_le _ _ _) ((add_le_add h₁ ((abs_sub_comm _ _).le.trans h₂)).trans ?_)
  exact le_of_eq (by unfold cost; ring)

theorem separate (h : Brownian.Law σ V)
    {P : ProbabilityMeasure (Spatial.Family ι)}
    (hP : MeasurePreserving Prod.fst (P : Measure (Spatial.Family ι)) ν)
    (hQ : MeasurePreserving Prod.snd (P : Measure (Spatial.Family ι))
      (Measure.pi fun _ => (ν : Measure Passage)))
    {a₀ b₀ : ι → ℝ} (hab : ∀ i, a₀ i ≤ b₀ i)
    (hs : Pairwise fun i j => b₀ i ≤ a₀ j ∨ b₀ j ≤ a₀ i)
    (hB : 1 ≤ B) {G H : ι → Pair → ℝ} (hG : ∀ i, Test B (G i)) (hH : ∀ i, Test B (H i))
    {E : Line × Spatial.Family ι → Prop}
    (he : Except (σ.prod P : Measure (Line × Spatial.Family ι)) δ E)
    (hi : ∀ w, E w → ∀ i, G i (w.1,w.2.1) = H i (pin (a₀ i) (b₀ i) w.1,w.2.2 i)) :
    |(∫ w, ∏ i, G i w ∂(σ.prod ν : Measure Pair)) -
      ∏ i, ∫ w, G i w ∂(σ.prod ν : Measure Pair)| ≤ cost B (Fintype.card ι)*δ := by
  let Ω := Line × Spatial.Family ι
  let μ := (σ.prod P : Measure Ω)
  have hp : MeasurePreserving (fun w : Ω => (w.1,w.2.1)) μ (σ.prod ν) :=
    (MeasurePreserving.id _).prod hP
  let U i (w : Pair) := H i (pin (a₀ i) (b₀ i) w.1,w.2)
  have hu (i) : Test B (U i) :=
    (hH i).comp (((measurable_pin _ _).comp measurable_fst).prodMk measurable_snd)
  have hv (i) : MeasurePreserving (fun w : Ω => (w.1,w.2.2 i)) μ (σ.prod ν) :=
    (MeasurePreserving.id _).prod ((measurePreserving_eval _ i).comp hQ)
  have hb := zero_le_one.trans hB
  have ht := independent_product h hab hs hQ hb hH
  have h₁ := mean_map hp (Test.product hb hG).measurable
  have h₂ := Fintype.prod_congr _ _ fun i => mean_map hp (hG i).measurable
  rw [← h₁,← h₂]
  refine compare_products hB (fun i => (hG i).comp hp.measurable)
    (fun i => (hu i).comp (hv i).measurable) he hi ?_
  exact ht.trans (Fintype.prod_congr _ _ fun i => (mean_map (hv i) (hu i).measurable).symm)

end
end KPZ.Jump
