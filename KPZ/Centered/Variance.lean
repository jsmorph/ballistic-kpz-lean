module

public import KPZ.Lattice.Resample
public import KPZ.Grid

@[expose] public section

namespace KPZ.Centered

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Resample

variable {ι X : Type*} [DecidableEq ι] {i : ι} {S : Finset ι}

private def exchange (S : Finset ι) (w : Draw ι X) (j : ι) :=
  if j ∈ S then (w j).swap else w j

private theorem pick_exchange (hi : i ∉ S) (w : Draw ι X) :
    pick {i} (exchange S w) = pick (insert i S) w := by
  funext j
  by_cases hj : j = i <;> simp [pick,exchange,hj,hi]; split <;> rfl

private theorem pick_insert_swap (hi : i ∉ S) (w : Draw ι X) :
    pick (insert i S) (swap i w) = pick S w := by
  funext j
  by_cases hj : j = i <;> simp [pick,swap,hj,hi]

def variation (f : (ι → X) → ℝ) (S : Finset ι) (w : Draw ι X) :=
  (f (pick ∅ w) - f (pick S w))^2

private theorem variation_step {f : (ι → X) → ℝ} (hi : i ∉ S) (w : Draw ι X) :
    variation f (insert i S) w + variation f (insert i S) (swap i w) ≤
    variation f S w + variation f S (swap i w) +
    (variation f {i} w + variation f {i} (exchange S w)) := by
  have he : pick ∅ (exchange S w) = pick S w := by funext j; simp [pick,exchange]; split <;> rfl
  have h₀ : pick ∅ (swap i w) = pick {i} w := by
    simpa using pick_swap (S := ∅) (by simp : i ∉ (∅ : Finset ι)) w
  simp only [variation,pick_exchange hi,pick_insert_swap hi,pick_swap hi,h₀,he]
  nlinarith only [sq_nonneg ((f (pick ∅ w) - f (pick {i} w)) -
    (f (pick S w) - f (pick (insert i S) w)))]

variable [MeasurableSpace X] [Fintype ι] (μ : ι → Measure X) [∀ i, IsProbabilityMeasure (μ i)]
  {f : (ι → X) → ℝ}

private theorem exchange_law (S : Finset ι) :
    MeasurePreserving (exchange S) (pairs μ) (pairs μ) := by
  apply measurePreserving_pi _ _
    (f := fun j (x : X × X) => if j ∈ S then x.swap else x)
  intro j
  by_cases hj : j ∈ S
  · simp only [hj,ite_true]
    exact Measure.measurePreserving_swap
  simp only [hj,ite_false]
  exact MeasurePreserving.id _

structure UnitTest (f : (ι → X) → ℝ) : Prop where
  meas : Measurable f
  bounds : ∀ x, f x ∈ Set.Icc (0:ℝ) 1

omit [Fintype ι] in
theorem UnitTest.variation_le (hf : UnitTest f) (S : Finset ι) (w : Draw ι X) :
    variation f S w ≤ 1 := by
  unfold variation
  have h := hf.bounds (pick ∅ w)
  have k := hf.bounds (pick S w)
  nlinarith only [h.1,h.2,k.1,k.2,mul_nonneg
    (show 0 ≤ 1 + (f (pick ∅ w) - f (pick S w)) by linarith [h.1,k.2])
    (show 0 ≤ 1 - (f (pick ∅ w) - f (pick S w)) by linarith [h.2,k.1])]

include μ in
theorem UnitTest.meas_variation (hf : UnitTest f) (S : Finset ι) : Measurable (variation f S) :=
  ((hf.meas.comp (pick_law μ ∅).measurable).sub
    (hf.meas.comp (pick_law μ S).measurable)).pow_const 2

theorem UnitTest.int_variation (hf : UnitTest f) (S : Finset ι) :
    Integrable (variation f S) (pairs μ) := by
  apply Integrable.of_bound (hf.meas_variation μ S).aestronglyMeasurable 1
  exact ae_of_all _ fun w => by
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ variation f S w from sq_nonneg _)]
    exact hf.variation_le S w

theorem UnitTest.step (hf : UnitTest f) (hi : i ∉ S) :
    (∫ w, variation f (insert i S) w ∂pairs μ) ≤
    (∫ w, variation f S w ∂pairs μ) + ∫ w, variation f {i} w ∂pairs μ := by
  have h (A : Finset ι) := (hf.int_variation μ A).add
    ((swap_law μ i).integrable_comp_of_integrable (hf.int_variation μ A))
  have he := (hf.int_variation μ {i}).add
    ((exchange_law μ S).integrable_comp_of_integrable (hf.int_variation μ {i}))
  have hu := integral_mono (h (insert i S)) ((h S).add he) (variation_step hi)
  rw [integral_add' (h S) he] at hu
  have eq (A : Finset ι) {φ : Draw ι X → Draw ι X}
      (hφ : MeasurePreserving φ (pairs μ) (pairs μ)) :
      ∫ w, (variation f A + variation f A ∘ φ) w ∂pairs μ =
        (∫ w, variation f A w ∂pairs μ) + ∫ w, variation f A w ∂pairs μ := by
    rw [integral_add' (hf.int_variation μ _) (hφ.integrable_comp_of_integrable
      (hf.int_variation μ _))]
    simp only [Function.comp_apply,integral_preserving hφ (hf.meas_variation μ A)]
  rw [eq _ (swap_law μ i),eq _ (swap_law μ i),eq _ (exchange_law μ S)] at hu
  linarith

theorem UnitTest.tensor (hf : UnitTest f) (S : Finset ι) :
    (∫ w, variation f S w ∂pairs μ) ≤ ∑ i ∈ S, ∫ w, variation f {i} w ∂pairs μ := by
  induction S using Finset.induction_on with
  | empty => simp [variation]
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi,add_comm]
    exact (hf.step μ hi).trans (add_le_add_left ih _)

def increase (f : (ι → X) → ℝ) (i : ι) (w : Draw ι X) :=
  max (f (pick {i} w) - f (pick ∅ w)) 0 ^ 2

include μ in
theorem UnitTest.meas_increase (hf : UnitTest f) (i : ι) : Measurable (increase f i) :=
  (((hf.meas.comp (pick_law μ {i}).measurable).sub
    (hf.meas.comp (pick_law μ ∅).measurable)).max measurable_const).pow_const 2

omit [Fintype ι] in
theorem UnitTest.increase_le (hf : UnitTest f) (i : ι) (w : Draw ι X) :
    increase f i w ≤ 1 := by
  have ha := (hf.bounds (pick ∅ w)).1
  have hb := (hf.bounds (pick {i} w)).2
  exact pow_le_one₀ (le_max_right _ _) (max_le (by linarith) zero_le_one)

theorem UnitTest.int_increase (hf : UnitTest f) (i : ι) :
    Integrable (increase f i) (pairs μ) := by
  apply Integrable.of_bound (hf.meas_increase μ i).aestronglyMeasurable 1
  exact ae_of_all _ fun w => by
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ increase f i w from sq_nonneg _)]
    exact hf.increase_le i w

private theorem UnitTest.int_step (hf : UnitTest f) (i : ι) :
    (∫ w, variation f {i} w ∂pairs μ) = 2 * ∫ w, increase f i w ∂pairs μ := by
  rw [two_mul]
  have hh := (swap_law μ i).integrable_comp_of_integrable (hf.int_increase μ i)
  have eq : variation f {i} = increase f i + increase f i ∘ swap i := by
    funext w
    have hi : i ∉ (∅ : Finset ι) := by simp
    have h₁ : pick {i} (swap i w) = pick ∅ w := pick_insert_swap hi w
    have h₀ : pick ∅ (swap i w) = pick {i} w := pick_swap hi w
    simp only [variation,Pi.add_apply,Function.comp_apply,increase,h₀,h₁]
    rcases le_total (f (pick ∅ w)) (f (pick {i} w)) with h|h
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
      ring
    rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
    ring
  rw [eq,integral_add' (hf.int_increase μ i) hh]
  simp only [Function.comp_apply,integral_preserving (swap_law μ i) (hf.meas_increase μ i)]

theorem UnitTest.resampling (hf : UnitTest f) {A B : Set (ι → X)}
    (ha : MeasurableSet A) (hb : MeasurableSet B)
    (h₀ : ∀ x ∈ A, f x = 0) (h₁ : ∀ x ∈ B, f x = 1) :
    (Measure.pi μ).real A * (Measure.pi μ).real B ≤
      2 * ∫ w, ∑ i, increase f i w ∂pairs μ := by
  have h := (measurePreserving_arrowProdEquivProdArrow X X ι μ μ).integral_comp'
    (fun z => (A ×ˢ B).indicator (1 : ((ι → X) × (ι → X)) → ℝ) z)
  rw [integral_indicator_one (ha.prod hb),measureReal_prod_prod] at h
  rw [← h, integral_finsetSum _ (fun i _ => hf.int_increase μ i),Finset.mul_sum]
  simp only [← hf.int_step μ]
  apply le_trans _ (hf.tensor μ Finset.univ)
  apply integral_mono _ (hf.int_variation μ Finset.univ)
  · intro w
    have hₐ : pick ∅ w = fun j => (w j).1 := by funext j; simp [pick]
    have hᵦ : pick Finset.univ w = fun j => (w j).2 := by funext j; simp [pick]
    change (A ×ˢ B).indicator 1 ((fun j => (w j).1),(fun j => (w j).2)) ≤ _
    rw [← hₐ,← hᵦ]
    by_cases hm : (pick ∅ w,pick Finset.univ w) ∈ A ×ˢ B
    · simp [Set.indicator_of_mem hm,variation,h₀ _ hm.1,h₁ _ hm.2]
    rw [Set.indicator_of_notMem hm]
    exact sq_nonneg _
  · exact (measurePreserving_arrowProdEquivProdArrow X X ι μ μ).integrable_comp_of_integrable
      ((integrable_const (1:ℝ)).indicator (ha.prod hb))

end
end KPZ.Centered
