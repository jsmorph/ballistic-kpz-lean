module

public import KPZ.Mixing.Flat
public import KPZ.Independence

@[expose] public section

namespace KPZ.Mixing

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open ProbabilityTheory Comparison.Endpoint

variable {Ω Λ ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
  {μ : Measure Ω} {ν : Measure Λ} {F G H : Ω → ℝ} {ε : ℝ}

structure UnitBound (F : Ω → ℝ) : Prop where
  measurable : Measurable F
  bound : ∀ x, |F x| ≤ 1

def error (μ : Measure Ω) (F G : Ω → ℝ) := ∫ x, |F x-G x| ∂μ

def bias [Fintype ι] (μ : Measure Ω) (X : ι → Ω → ℝ) :=
  |(∫ x, ∏ i, X i x ∂μ) - ∏ i, ∫ x, X i x ∂μ|

theorem UnitBound.comp (h : UnitBound F) {g : Λ → Ω} (hg : Measurable g) :
    UnitBound (F ∘ g) := ⟨h.measurable.comp hg,fun _ => h.bound _⟩

private theorem product_bound {a : ι → ℝ} (ha : ∀ i, |a i| ≤ 1) (I : Finset ι) :
    |∏ i ∈ I, a i| ≤ 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => ha i)

theorem product_error {a b : ι → ℝ} (ha : ∀ i, |a i| ≤ 1) (hb : ∀ i, |b i| ≤ 1)
    (I : Finset ι) :
    |∏ i ∈ I, a i - ∏ i ∈ I, b i| ≤ ∑ i ∈ I, |a i - b i| := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.sum_insert hi]
    have h := abs_sub_le (a i * ∏ j ∈ I, a j) (b i * ∏ j ∈ I, a j)
      (b i * ∏ j ∈ I, b j)
    rw [← sub_mul,← mul_sub,abs_mul,abs_mul] at h
    exact h.trans (add_le_add (mul_le_of_le_one_right (abs_nonneg _) (product_bound ha I))
      ((mul_le_of_le_one_left (abs_nonneg _) (hb i)).trans ih))

theorem UnitBound.prod {X : ι → Ω → ℝ} (h : ∀ i, UnitBound (X i)) (I : Finset ι) :
    UnitBound (fun x => ∏ i ∈ I, X i x) :=
  ⟨Finset.measurable_prod _ (fun i _ => (h i).measurable),
    fun x => product_bound (fun i => (h i).bound x) I⟩

theorem error_comp (h : UnitBound F) (g : UnitBound G) {f : Λ → Ω}
    (hf : MeasurePreserving f ν μ) :
    error ν (F ∘ f) (G ∘ f) = error μ F G :=
  integral_preserving hf (f := fun x => |F x-G x|) (by have := h.measurable; have := g.measurable; fun_prop)

theorem bias_comp [Fintype ι] {X : ι → Ω → ℝ} (h : ∀ i, UnitBound (X i)) {f : Λ → Ω}
    (hf : MeasurePreserving f ν μ) :
    bias ν (fun i => X i ∘ f) = bias μ X := by
  unfold bias
  simp only [Function.comp_apply,integral_preserving hf (UnitBound.prod h Finset.univ).measurable,
    integral_preserving hf (h _).measurable]

variable [IsProbabilityMeasure μ]

theorem UnitBound.integrable (h : UnitBound F) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    Integrable F μ :=
  (integrable_const (1:ℝ)).mono' h.measurable.aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact h.bound x)

theorem UnitBound.mean (h : UnitBound F) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    |∫ x, F x ∂μ| ≤ 1 := by
  apply abs_integral_le_integral_abs.trans
  simpa using integral_mono (h.integrable μ).abs (integrable_const (1:ℝ)) h.bound

theorem UnitBound.difference (h : UnitBound F) (g : UnitBound G) :
    |(∫ x, F x ∂μ) - ∫ x, G x ∂μ| ≤ error μ F G := by
  rw [← integral_sub (h.integrable _) (g.integrable _)]
  exact abs_integral_le_integral_abs

theorem error_triangle (h : UnitBound F) (g : UnitBound G) (k : UnitBound H) :
    error μ F H ≤ error μ F G + error μ G H := by
  unfold error
  have hf := h.integrable μ
  have hg := g.integrable μ
  have hk := k.integrable μ
  apply le_trans _ (integral_add (hf.sub hg).abs (hg.sub hk).abs).le
  exact integral_mono (hf.sub hk).abs ((hf.sub hg).abs.add (hg.sub hk).abs)
    (fun x => abs_sub_le _ _ _)

theorem error_except (h : UnitBound F) (g : UnitBound G)
    (he : Except μ ε (fun x => F x = G x)) : error μ F G ≤ 2*ε := by
  have hm := (measurableSet_eq_fun h.measurable g.measurable).compl
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2))
  change _ ≤ 2 * μ.real {x | F x = G x}ᶜ
  rw [mul_comm,← smul_eq_mul,← integral_indicator_const (2:ℝ) hm]
  apply integral_mono ((h.integrable μ).sub (g.integrable μ)).abs
    ((integrable_const (2:ℝ)).indicator hm)
  intro x
  by_cases hx : F x = G x
  · simp [hx]
  rw [Set.indicator_of_mem (show x ∈ {y | F y = G y}ᶜ from hx)]
  change |F x - G x| ≤ 2
  linarith only [abs_sub (F x) (G x),h.bound x,g.bound x]


variable [Fintype ι] {X Y : ι → Ω → ℝ}

theorem bias_le_two (h : ∀ i, UnitBound (X i)) : bias μ X ≤ 2 := by
  unfold bias
  apply (abs_sub _ _).trans
  linarith only [(UnitBound.prod h Finset.univ).mean μ,
    product_bound (fun i => (h i).mean μ) Finset.univ]

theorem bias_le (h : ∀ i, UnitBound (X i)) (g : ∀ i, UnitBound (Y i))
    (hi : iIndepFun Y μ) (he : ∀ i, error μ (X i) (Y i) ≤ ε) :
    bias μ X ≤ 2 * Fintype.card ι * ε := by
  have h₁ : |(∫ x, ∏ i, X i x ∂μ) - ∫ x, ∏ i, Y i x ∂μ| ≤ ∑ i, error μ (X i) (Y i) := by
    have hf := UnitBound.prod h Finset.univ
    have hg := UnitBound.prod g Finset.univ
    apply (hf.difference hg).trans
    have hu (i) : Integrable (fun x => |X i x - Y i x|) μ :=
      (((h i).integrable μ).sub ((g i).integrable μ)).abs
    unfold error
    rw [← integral_finsetSum _ (fun i _ => hu i)]
    exact integral_mono ((hf.integrable μ).sub (hg.integrable μ)).abs
      (integrable_finsetSum _ (fun i _ => hu i)) fun x =>
        product_error (fun i => (h i).bound x) (fun i => (g i).bound x) _
  have h₂ := product_error (fun i => (h i).mean μ) (fun i => (g i).mean μ) Finset.univ
  have h₃ := h₂.trans (Finset.sum_le_sum fun i _ => (h i).difference (g i))
  rw [hi.integral_fun_prod_eq_prod_integral (fun i => (g i).measurable.aestronglyMeasurable)] at h₁
  have h₄ := Finset.sum_le_sum (s := Finset.univ) fun i _ => he i
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h₄
  unfold bias
  apply (abs_sub_le _ (∏ i, ∫ x, Y i x ∂μ) _).trans
  rw [abs_sub_comm (∏ i, ∫ x, Y i x ∂μ)]
  linarith only [h₁,h₃,h₄]

end
end KPZ.Mixing
