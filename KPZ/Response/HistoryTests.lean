module

public import KPZ.SingleRing

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

namespace Harris

def Test {α : Type} (F : α → ℝ) : Prop := ∀ r, F r ∈ Set.Icc (0:ℝ) 1

namespace Test

variable {α β : Type} {F G : α → ℝ}

theorem mul (h : Test F) (g : Test G) : Test (fun r => F r * G r) :=
  fun r => ⟨mul_nonneg (h r).1 (g r).1,
    (mul_le_of_le_one_right (h r).1 (g r).2).trans (h r).2⟩

theorem comp (h : Test F) (f : β → α) : Test (fun r => F (f r)) := fun _ => h _

theorem complement (h : Test F) : Test (fun r => 1 - F r) :=
  fun r => ⟨sub_nonneg.mpr (h r).2,sub_le_self _ (h r).1⟩

theorem indicator (E : Set α) : Test (E.indicator (fun _ => 1)) := by
  intro r
  by_cases hr : r ∈ E <;> simp [hr]

theorem integrable [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (h : Test F) (μ : Measure α) [IsFiniteMeasure μ] : Integrable F μ :=
  (integrable_const (1:ℝ)).mono_nonneg Measurable.of_discrete.aestronglyMeasurable
    (ae_of_all _ fun r => (h r).1) (ae_of_all _ fun r => (h r).2)

theorem mean [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (h : Test F) (μ : Measure α) [IsProbabilityMeasure μ] : (∫ r, F r ∂μ) ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg fun _ => (h _).1,?_⟩
  simpa using integral_mono (h.integrable μ) (integrable_const (1:ℝ)) (fun _ => (h _).2)

end Test

def Increasing {α : Type} [Preorder α] (F : History → α) : Prop :=
  ∀ ⦃r s : History⦄, r.Sublist s → F r ≤ F s

def Decreasing {α : Type} [Preorder α] (F : History → α) : Prop :=
  ∀ ⦃r s : History⦄, r.Sublist s → F s ≤ F r

def Deficit (B : Box) (t : ℝ≥0) (d : ℝ) : Prop :=
  ∀ ⦃F G : History → ℝ⦄, Test F → Test G → Increasing F → Increasing G →
    (∫ r, F r ∂historyLaw B t) * (∫ r, G r ∂historyLaw B t) ≤
      (∫ r, F r * G r ∂historyLaw B t) + d

variable {B : Box} {s t : ℝ≥0} {F G : History → ℝ}

theorem nonempty_bound (B : Box) (t : ℝ≥0) :
    (historyLaw B t).real ({[]}:Set History)ᶜ ≤ B.card*(t:ℝ) := by
  rw [probReal_compl_eq_one_sub (measurableSet_singleton _),measureReal_def,
    history_atom t (by simp),weight]
  simp only [List.length_nil,pow_zero,Nat.factorial_zero,Nat.cast_one,mul_one,div_one,
    ENNReal.toReal_ofReal (exp_pos _).le]
  linarith only [add_one_le_exp (-(B.card:ℝ)*t)]

theorem increment (hF : Test F) (B : Box) (t : ℝ≥0) :
    (∫ r, F r ∂historyLaw B t) - F [] ≤ B.card*(t:ℝ) := by
  let E := ({[]}:Set History)ᶜ
  have hm : MeasurableSet E := (measurableSet_singleton _).compl
  have h : ∀ r, F r - F [] ≤ E.indicator (fun _ => 1) r := by
    intro r
    by_cases hr : r = []
    · simp [E,hr]
    simp only [Set.indicator_of_mem (show r ∈ E from hr)]
    exact (sub_le_self _ (hF []).1).trans (hF r).2
  have h₀ := integral_mono ((hF.integrable (historyLaw B t)).sub (integrable_const _))
    ((integrable_const _).indicator hm) h
  simp only [Pi.sub_apply] at h₀
  rw [integral_sub (hF.integrable _) (integrable_const _),integral_const,probReal_univ,
    one_smul,integral_indicator_const _ hm,smul_eq_mul,mul_one] at h₀
  exact h₀.trans (nonempty_bound _ _)

theorem short (B : Box) (t : ℝ≥0) : Deficit B t ((B.card*(t:ℝ))^2) := by
  intro F G hF hG hi hj
  let μ := historyLaw B t
  have h₂ : 0 ≤ (∫ r, G r ∂μ) - G [] := by
    apply sub_nonneg.mpr
    simpa using integral_mono (integrable_const (G [])) (hG.integrable μ)
      (fun r => hj (List.nil_sublist r))
  have h₃ := mul_le_mul (increment hF B t) (increment hG B t) h₂ (by positivity)
  have h₄ : (∫ r, F [] * G r + F r * G [] - F [] * G [] ∂μ) ≤ ∫ r, F r * G r ∂μ := by
    apply integral_mono ((((hG.integrable μ).const_mul _).add
      ((hF.integrable μ).mul_const _)).sub (integrable_const _)) ((hF.mul hG).integrable μ)
    intro r
    dsimp
    linarith only [mul_nonneg (sub_nonneg.mpr (hi (List.nil_sublist r)))
      (sub_nonneg.mpr (hj (List.nil_sublist r)))]
  rw [integral_sub (f := fun r => F [] * G r + F r * G [])
    (((hG.integrable μ).const_mul _).add ((hF.integrable μ).mul_const _))
    (integrable_const _), integral_add ((hG.integrable μ).const_mul _)
    ((hF.integrable μ).mul_const _),integral_const_mul,integral_mul_const,integral_const,
    probReal_univ,one_smul] at h₄
  linarith only [h₃,h₄]

end Harris

end Response

end
end KPZ
