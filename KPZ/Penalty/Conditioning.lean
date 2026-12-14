module

public import KPZ.Penalty.Defect
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

@[expose] public section

namespace KPZ.Penalty

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

section Product

variable {X Y : Type*} {m : MeasurableSpace X} {n : MeasurableSpace Y}
  [mX : MeasurableSpace X] [mY : MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- Independent auxiliary observations do not change a conditional mean on the first factor. -/
theorem condExp_fst (hm : m ≤ mX) (hn : n ≤ mY) {f : X → ℝ} (hf : Integrable f μ) :
    (fun p : X × Y => μ[f | m] p.1) =ᵐ[μ.prod ν]
      (μ.prod ν)[fun p => f p.1 | m.prod n] := by
  have hp := MeasurableSpace.prod_mono hm hn
  have hi : Integrable (fun p : X × Y => μ[f | m] p.1) (μ.prod ν) :=
    integrable_condExp.comp_fst ν
  refine ae_eq_condExp_of_forall_setIntegral_eq (μ := μ.prod ν) hp
    (f := fun p => f p.1) (g := fun p => μ[f | m] p.1)
    (hf.comp_fst ν) (fun _ _ _ => hi.integrableOn) ?_ ?_
  · intro s hs _
    rw [← integral_indicator (hp s hs),← integral_indicator (hp s hs),
      integral_prod_symm _ (hi.indicator (hp s hs)),
      integral_prod_symm _ ((hf.comp_fst ν).indicator (hp s hs))]
    apply integral_congr_ae
    refine ae_of_all _ fun y => ?_
    let t : Set X := (fun x => (x,y)) ⁻¹' s
    have ht : MeasurableSet[m] t := hs.preimage (@measurable_prodMk_right X Y m n y)
    have he (g : X → ℝ) : (fun x => s.indicator (fun p => g p.1) (x,y)) = t.indicator g := by
      funext x
      exact (Set.indicator_comp_right (s := s) (g := fun p => g p.1) (fun x => (x,y))).symm
    dsimp only
    rw [he,he,integral_indicator (hm _ ht),integral_indicator (hm _ ht)]
    exact setIntegral_condExp hm hf ht
  · exact (stronglyMeasurable_condExp.comp_measurable (@measurable_fst X Y m n)).aestronglyMeasurable

end Product

def observe (S : Finset Point) (z : Environment) : S → Bool :=
  fun i => z i.val.1 i.val.2

abbrev localBits (S : Finset Point) : MeasurableSpace Environment :=
  MeasurableSpace.comap (observe S) inferInstance

theorem localBits_le (S : Finset Point) : localBits S ≤ (inferInstance : MeasurableSpace Environment) :=
  Measurable.comap_le (Measurable.of_eval fun i =>
    (measurable_pi_apply i.val.2).comp (measurable_pi_apply i.val.1))

theorem condExp_bits_bounded (Λ : ℕ) (S : Finset Point) (f : Environment → ℝ) :
    ∃ C : ℝ, ∀ z, |(world Λ)[f | localBits S] z| ≤ C := by
  have hm := stronglyMeasurable_condExp (f := f) (μ := world Λ) (m := localBits S)
  obtain ⟨g,_,he⟩ := Measurable.exists_eq_measurable_comp (f := observe S) hm.measurable
  obtain ⟨C,hC⟩ := (Set.finite_range (fun b => |g b|)).bddAbove
  exact ⟨C,fun z => by rw [he]; exact hC ⟨observe S z,rfl⟩⟩

def totalIncrement (Λ : ℕ) (A : Finset (Vertex × Vertex)) (z : Environment) :=
  ∑ p ∈ A, |correction Λ p.2 z - correction Λ p.1 z|

theorem integrable_totalIncrement (Λ : ℕ) (A : Finset (Vertex × Vertex)) :
    Integrable (totalIncrement Λ A) (world Λ) :=
  integrable_finsetSum _ (fun i _ => ((integrable_correction Λ i.2).sub
    (integrable_correction Λ i.1)).abs)

theorem le_totalIncrement (Λ : ℕ) (A : Finset (Vertex × Vertex)) (z : Environment)
    {a b : Vertex} (h : (a,b) ∈ A) :
    |correction Λ b z - correction Λ a z| ≤ totalIncrement Λ A z :=
  Finset.single_le_sum (f := fun p : Vertex × Vertex =>
    |correction Λ p.2 z - correction Λ p.1 z|) (fun _ _ => abs_nonneg _) h

/-- The same bound works for all independent auxiliary inputs and all random
increments selected from the finite set, even when the selection uses those inputs. -/
theorem conditional_increments (Λ : ℕ) (S : Finset Point) (A : Finset (Vertex × Vertex)) :
    ∃ C : ℝ, ∀ {Y : Type*} {n : MeasurableSpace Y} [mY : MeasurableSpace Y]
      (ν : Measure Y) [IsFiniteMeasure ν], n ≤ mY → ∀ F : Environment × Y → ℝ,
      AEStronglyMeasurable F ((world Λ).prod ν) →
      (∀ᵐ p ∂(world Λ).prod ν, |F p| ≤ totalIncrement Λ A p.1) →
      ∀ᵐ p ∂(world Λ).prod ν,
        |((world Λ).prod ν)[F | (localBits S).prod n] p| ≤ C := by
  obtain ⟨C,hC⟩ := condExp_bits_bounded Λ S (totalIncrement Λ A)
  refine ⟨C,?_⟩
  intro Y n mY ν hν hn F hF h
  have hi := integrable_totalIncrement Λ A
  have hg : Integrable F ((world Λ).prod ν) :=
    (hi.comp_fst ν).mono' hF (by simpa only [Real.norm_eq_abs] using h)
  have h₁ := condExp_mono (m := (localBits S).prod n) hg.abs (hi.comp_fst ν) h
  have h₂ := condExp_fst (ν := ν) (localBits_le S) hn hi
  have h₃ := abs_condExp_ae_le_condExp_abs (m := (localBits S).prod n) (μ := (world Λ).prod ν) F
  filter_upwards [h₁,h₂,h₃] with p h₁ h₂ h₃
  exact h₃.trans (h₁.trans (h₂.symm.le.trans ((le_abs_self _).trans (hC p.1))))

end
end KPZ.Penalty
