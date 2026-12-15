module

public import KPZ.Jump.Output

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

variable {ι : Type} [Fintype ι]

def Mixing (σ : LineLaw) (ν : FieldLaw) (A T : ℝ≥0) (C p : ℝ) : Prop :=
  ∀ τ : Time, τ.val ≤ T → ∀ u M R : ℝ, 1 ≤ u → 1 ≤ M → C*u^p ≤ R →
  ∀ (ι : Type) [Fintype ι] (a b : ι → ℝ), (∀ i, a i ≤ b i) →
    (∀ i, b i ≤ a i + M*canonicalWidth τ) → Separated τ R a b →
  ∀ g : ι → Line, (∀ i, LipschitzWith A (g i)) →
  ∀ B : ℝ, 1 ≤ B → ∀ φ : ι → Observation → ℝ, (∀ i, Test B (φ i)) →
    |(∫ w, ∏ i, φ i (observe τ (a i) (b i) (g i) w) ∂(σ.prod ν : Measure Pair)) -
      ∏ i, ∫ w, φ i (observe τ (a i) (b i) (g i) w) ∂(σ.prod ν : Measure Pair)| ≤
        cost B (Fintype.card ι)*(C * Fintype.card ι * (M+1) * exp (-u))

theorem join (hab : a ≤ b) (hcd : c ≤ d) (hs : Disjoint (Icc a b) (Icc c d)) :
    b ≤ c ∨ d ≤ a := by
  by_contra! h
  exact Set.disjoint_left.mp hs
    (show max a c ∈ Icc a b from ⟨le_max_left _ _,max_le hab h.1.le⟩) ⟨le_max_right _ _,max_le h.2.le hcd⟩

theorem mixing (h : Brownian.Law σ V) (hs : OutputBound σ ν) (A T : ℝ≥0) :
    ∃ C p : ℝ, 1 ≤ C ∧ 1 ≤ p ∧ Mixing σ ν A T C p := by
  obtain ⟨C,p,hC,hp,hb⟩ := hs A T
  refine ⟨C,p,hC,hp,?_⟩
  intro τ ht u M R hu hM hR ι _ a b hab hM' hsep g hg B hB φ hφ
  obtain ⟨P,hP,hQ,hE⟩ := hb τ ht u M R hu hM hR ι a b hab hM' hsep
  let l i := a i - R*canonicalWidth τ
  let r i := b i + R*canonicalWidth τ
  have hw := canonicalWidth_pos τ
  have hR' : 0 ≤ R := le_trans (mul_nonneg (zero_le_one.trans hC)
    (rpow_nonneg (zero_le_one.trans hu) p)) hR
  have hl (i) : l i ≤ a i := sub_le_self _ (by positivity)
  have hr (i) : b i ≤ r i := le_add_of_nonneg_right (by positivity)
  have hlr (i) : l i ≤ r i := (hl i).trans ((hab i).trans (hr i))
  have hd : Pairwise fun i j => r i ≤ l j ∨ r j ≤ l i :=
    fun i j hij => join (hlr i) (hlr j) (hsep hij)
  refine separate h hP hQ hlr hd hB
    (fun i => (hφ i).comp (measurable_observe _ _ _ (g i)))
    (fun i => (hφ i).comp (measurable_localView τ (l i) (r i) (a i) (b i) (g i))) hE ?_
  intro w hw i
  exact congrArg (φ i) (local_observe (hab i) (hl i) (hr i) w.2.1 (w.2.2 i)
    (g i) (hw _ (hg i) i))

end
end KPZ.Jump
