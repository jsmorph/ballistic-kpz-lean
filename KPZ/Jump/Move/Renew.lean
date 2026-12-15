module

public import KPZ.Jump.Move.Fresh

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

variable {μ : Measure Duo} {D₀ : Duo → Duo} {U₀ : Duo → Line} {G₀ : Duo × Passage → Line}

structure Renew (μ : Measure Duo) (ν : FieldLaw) (D₀ : Duo → Duo)
    (U₀ : Duo → Line) (G₀ : Duo × Passage → Line) (ε : ℝ) : Prop where
  measurable : Measurable G₀
  compare : ∀ φ : Duo × Line → ℝ, Test 1 φ →
    |(∫ w, φ (D₀ w,U₀ w) ∂μ) -
      ∫ w, ∫ F, φ (D₀ w,G₀ (D₀ w,F)) ∂(ν : Measure Passage) ∂μ| ≤ ε

theorem Fresh.renew (h : Fresh σ ν τ d a b c e ε) {X : Pair → Duo}
    (hx : MeasurePreserving X (σ.prod ν : Measure Pair) μ)
    (hD : Measurable D₀) (hU : Measurable U₀) (hG : Measurable G₀)
    {mapView : Views → Duo × Line} (hm : Measurable mapView)
    (h₁ : ∀ w : Pair, mapView (views τ a b c e w) = (D₀ (X w),U₀ (X w)))
    (h₂ : ∀ (w : Pair) F, mapView (replace τ d a b c e (w,F)) =
      (D₀ (X w),G₀ (D₀ (X w),F))) : Renew μ ν D₀ U₀ G₀ ε := by
  refine ⟨hG,fun φ hφ => ?_⟩
  have hi : Measurable (fun w => φ (D₀ w,U₀ w)) := hφ.measurable.comp (hD.prodMk hU)
  have hj : Test 1 (fun p : Duo × Passage => φ (D₀ p.1,G₀ (D₀ p.1,p.2))) :=
    hφ.comp ((hD.comp measurable_fst).prodMk (hG.comp ((hD.comp measurable_fst).prodMk
      measurable_snd)))
  rw [← mean_map hx hi,← mean_map hx (hj.integrate_right (ν : Measure Passage)).measurable]
  have he := h _ (hφ.comp hm)
  simp only [Function.comp_apply,h₁,h₂] at he
  exact he

def unshift (l z : ℝ) (w : Views) : Duo × Line :=
  ((portion l z (rebase w.1 (w.1 l)),rebase w.2.2 (w.1 l)),rebase w.2.1 (w.1 l))

def newLeft (τ : Time) (d a b : ℝ) (w : Duo × Passage) :=
  portion a b (fresh τ d a b w.1.1 w.2)

@[fun_prop] theorem measurable_unshift (l z : ℝ) : Measurable (unshift l z) := by
  unfold unshift rebase;fun_prop

@[fun_prop] theorem measurable_newLeft (τ : Time) (d a b : ℝ) :
    Measurable (newLeft τ d a b) := by unfold newLeft fresh;fun_prop

theorem portion_rebase (a b : ℝ) (f : Line) (x : ℝ) :
    portion a b (rebase f x) = rebase (portion a b f) x := rfl

theorem fresh_rebase (hl : l ≤ a-d) (hr : b+d ≤ z) (hab : a-d ≤ b+d)
    (τ : Time) (f : Line) (x : ℝ) (F : Passage) :
    fresh τ d a b (portion l z (rebase f x)) F = rebase (fresh τ d a b f F) x := by
  ext y
  rw [fresh,fresh,rebase_apply,sub_eq_add_neg]
  apply local_shift hab
  intro r hr'
  rw [portion_inside (show r ∈ Icc l z from ⟨hl.trans hr'.1,hr'.2.trans hr⟩),
    rebase_apply,sub_eq_add_neg]

theorem Fresh.left (h : Fresh σ ν τ d a b c e ε)
    (hl : l ≤ a-d) (hr : b+d ≤ z) (hab : a-d ≤ b+d) :
    Renew (source σ ν τ l) ν (cut l z c e) (fun w => portion a b w.2)
      (newLeft τ d a b) ε := by
  refine h.renew (source_law _ _ _ _) (measurable_cut _ _ _ _)
    ((measurable_portion _ _).comp measurable_snd) (measurable_newLeft _ _ _ _)
    (measurable_unshift l z) (fun _ => rfl) ?_
  intro w F
  simp only [unshift,replace,newLeft,Function.comp_apply,anchor,step,cut,
    fresh_rebase hl hr hab]
  rfl

end
end KPZ.Jump
