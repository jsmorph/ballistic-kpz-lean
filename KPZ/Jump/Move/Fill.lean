module

public import KPZ.Jump.Move.Laws
public import KPZ.Response.Condition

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
open Response (NormBound)

variable {μ μ' : Measure Duo} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
  {D₀ : Duo → Duo} {π₀ : Duo → Line} {φ : Duo → ℝ}

abbrev Draw := Duo × unitInterval

structure Fill (μ : Measure Duo) (D₀ : Duo → Duo) (π₀ : Duo → Line) where
  fn : Draw → Line
  measurable : Measurable fn
  restore : ∀ Ψ : Duo × Line → ℝ, Test 1 Ψ →
    (∫ w, ∫ u : unitInterval, Ψ (D₀ w,fn (D₀ w,u)) ∂volume ∂μ) =
      ∫ w, Ψ (D₀ w,π₀ w) ∂μ

attribute [fun_prop] Fill.measurable

theorem fill (μ : Measure Duo) [IsProbabilityMeasure μ] (hD : Measurable D₀)
    (hπ₀ : Measurable π₀) : Nonempty (Fill μ D₀ π₀) := by
  let γ := μ.map (fun w => (D₀ w,π₀ w))
  obtain ⟨g,hg⟩ := Response.Transport.realization γ
  have he : γ.fst = μ.map D₀ := Measure.fst_map_prodMk hD hπ₀
  rw [he] at hg
  have hh : MeasurePreserving D₀ μ (μ.map D₀) := ⟨hD,rfl⟩
  have hi : MeasurePreserving (fun w : Draw => (D₀ w.1,g (D₀ w.1,w.2)))
      (μ.prod volume) γ := hg.comp (hh.prod (MeasurePreserving.id (volume : Measure unitInterval)))
  refine ⟨⟨g,hg.measurable.snd,fun Ψ hΨ => ?_⟩⟩
  have hm : MeasurePreserving (fun w => (D₀ w,π₀ w)) μ γ := ⟨hD.prodMk hπ₀,rfl⟩
  have hw := (mean_map hi hΨ.measurable).trans (mean_map hm hΨ.measurable).symm
  have h₁ := (hΨ.comp hi.measurable).integrable (μ.prod (volume : Measure unitInterval))
  simp only [Function.comp_def] at h₁
  rw [integral_prod _ h₁] at hw
  exact hw

def mix (g : Draw → Line) (D₀ : Duo → Duo) (w : Draw) : Duo :=
  (g (D₀ w.1,w.2),w.1.2)

theorem measurable_mix {g : Draw → Line} (hg : Measurable g) (hD : Measurable D₀) :
    Measurable (mix g D₀) := by unfold mix;fun_prop

structure Interpolation (μ μ' : Measure Duo) (D₀ : Duo → Duo) (ε : ℝ) where
  left : Fill μ' D₀ Prod.fst
  right : Fill μ D₀ Prod.snd
  measurable : Measurable D₀
  close : Near (μ.map D₀) (μ'.map D₀) ε

namespace Interpolation

def law (Γ : Interpolation μ μ' D₀ ε) :=
  (μ.prod (volume : Measure unitInterval)).map (mix Γ.left.fn D₀)

instance (Γ : Interpolation μ μ' D₀ ε) : IsProbabilityMeasure Γ.law :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_mix Γ.left.measurable Γ.measurable).aemeasurable).mpr inferInstance

theorem exists_of_near (hD : Measurable D₀)
    (h : Near (μ.map D₀) (μ'.map D₀) ε) : Nonempty (Interpolation μ μ' D₀ ε) := by
  obtain ⟨g⟩ := fill μ' hD (measurable_fst (β := Line) (α := Line))
  obtain ⟨f⟩ := fill μ hD (measurable_snd (β := Line) (α := Line))
  exact ⟨g,f,hD,h⟩

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] in
theorem data (Γ : Interpolation μ μ' D₀ ε) (hφ : Test 1 φ) :
    |(∫ w, φ (D₀ w) ∂μ) - ∫ w, φ (D₀ w) ∂μ'| ≤ ε := by
  have he := Γ.close φ hφ
  rw [integral_map Γ.measurable.aemeasurable hφ.measurable.aestronglyMeasurable,
    integral_map Γ.measurable.aemeasurable hφ.measurable.aestronglyMeasurable] at he
  exact he

omit [IsProbabilityMeasure μ'] in
theorem forward (Γ : Interpolation μ μ' D₀ ε) (hφ : Test 1 φ) :
    (∫ w, φ w ∂Γ.law) = ∫ w, ∫ u : unitInterval, φ (Γ.left.fn (D₀ w,u),w.2) ∂volume ∂μ := by
  have hm := measurable_mix Γ.left.measurable Γ.measurable
  have hi := (hφ.comp hm).integrable (μ.prod (volume : Measure unitInterval))
  simp only [Function.comp_def] at hi
  rw [law,integral_map hm.aemeasurable hφ.measurable.aestronglyMeasurable,integral_prod _ hi]
  rfl

omit [IsProbabilityMeasure μ'] in
theorem backward (Γ : Interpolation μ μ' D₀ ε) (hφ : Test 1 φ) :
    |(∫ w, φ w ∂Γ.law) -
      ∫ w, ∫ u : unitInterval, φ (w.1,Γ.right.fn (D₀ w,u)) ∂volume ∂μ'| ≤ ε := by
  let Ψ (d : Duo) (u v : unitInterval) := φ (Γ.left.fn (d,u),Γ.right.fn (d,v))
  have hΨ : Test 1 (fun p : (Duo × unitInterval) × unitInterval => Ψ p.1.1 p.1.2 p.2) :=
    hφ.comp (show Measurable (fun p : (Duo × unitInterval) × unitInterval =>
      (Γ.left.fn (p.1.1,p.1.2),Γ.right.fn (p.1.1,p.2))) by fun_prop)
  have hi : Test 1 (fun d : Duo => ∫ u : unitInterval, ∫ v : unitInterval, Ψ d u v ∂volume ∂volume) :=
    (hΨ.integrate_right volume).integrate_right volume
  have h₁ : Test 1 (fun p : Duo × Line => ∫ u : unitInterval,
      φ (Γ.left.fn (p.1,u),p.2) ∂volume) :=
    (hφ.comp (show Measurable (fun p : (Duo × Line) × unitInterval =>
      (Γ.left.fn (p.1.1,p.2),p.1.2)) by fun_prop)).integrate_right volume
  have h₂ : Test 1 (fun p : Duo × Line => ∫ v : unitInterval,
      φ (p.2,Γ.right.fn (p.1,v)) ∂volume) :=
    (hφ.comp (show Measurable (fun p : (Duo × Line) × unitInterval =>
      (p.1.2,Γ.right.fn (p.1.1,p.2))) by fun_prop)).integrate_right volume
  rw [Γ.forward hφ,← Γ.right.restore _ h₁,← Γ.left.restore _ h₂]
  have swap (w : Duo) :
      (∫ v : unitInterval, ∫ u : unitInterval, Ψ (D₀ w) u v ∂volume ∂volume) =
      ∫ u : unitInterval, ∫ v : unitInterval, Ψ (D₀ w) u v ∂volume ∂volume := by
    apply integral_integral_swap
    exact (hΨ.comp (show Measurable (fun p : unitInterval × unitInterval =>
      ((D₀ w,p.2),p.1)) by fun_prop)).integrable _
  have he := Γ.data hi
  have hleft := integral_congr_ae (μ := μ) (ae_of_all _ swap)
  rw [← hleft] at he
  exact he

end Interpolation

end
end KPZ.Jump
