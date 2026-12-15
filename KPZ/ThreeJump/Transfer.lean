module

public import KPZ.Jump.Cycle
public import KPZ.Flat.Products

@[expose] public section

namespace KPZ.ThreeJump

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Jump
noncomputable section

variable {σ : LineLaw} {ν : FieldLaw} {τ : Time}
  {a b c p q r s x y z u R A B C K : ℝ} {w : Pair}

abbrev Tests := Fin 3 → ℝ → ℝ

def coefficients (p q : ℝ) : Fin 3 → ℝ := ![-p/2,(p-q)/2,q/2]

def product (τ : Time) (a b c p q : ℝ) (φ : Tests) (w : Pair) : ℝ :=
  ∏ i, φ i (gain τ (slope a b c p q) (![a,b,c] i) w)

private def detect (x : Fin 3 → ℝ) (φ : Tests) (v : Flat.Images) :=
  ∏ i, φ i (v.2 (x i) - v.1 (x i))

private theorem measurable_detect (x : Fin 3 → ℝ) {φ : Tests} (hφ : ∀ i, Measurable (φ i)) :
    Measurable (detect x φ) :=
  Finset.measurable_prod _ fun i _ => (hφ i).comp
    ((((continuous_eval_const (x i)).comp continuous_snd).sub
      ((continuous_eval_const (x i)).comp continuous_fst)).measurable)

private theorem density (a b c p q : ℝ) (v : Flat.Images) {φ ψ : Tests}
    (h : ∀ i y, φ i y = exp (coefficients p q i * y) * ψ i y) :
    exp (energy a b c p q v.1) * detect ![a,b,c] φ v =
      exp (energy a b c p q v.2) * detect ![a,b,c] ψ v := by
  simp only [detect,h,Finset.prod_mul_distrib,← mul_assoc]
  congr 1
  rw [Fin.prod_univ_three,← exp_add,← exp_add,← exp_add]
  congr 1
  simp [coefficients,energy,Drift.gap]
  ring

private theorem reverse (τ : Time) (a b c p q : ℝ) (ψ : Tests) (w : Pair) :
    let v := Flat.pin (Flat.against τ (Flat.sign w))
    exp (energy a b c p q v.2) * detect ![a,b,c] ψ v =
      exp (energy a b c (-p) (-q) w.1) * detect ![a,b,c] ψ (Flat.along τ w) := by
  intro v
  have h : energy a b c p q v.2 = energy a b c (-p) (-q) w.1 := by
    simp [energy,Drift.gap,v,Flat.pin,Flat.against,Flat.sign]
    ring
  rw [h]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  simp [v,Flat.pin,Flat.against,Flat.sign,Flat.back,Flat.along]
  ring

/-- Transfer bounded tests of the three currents from the input tilt to
the output tilt.  Negating the reverse input changes both slopes’ signs. -/
theorem transfer (hσ : Brownian.Law σ 2) (ha : Flat.Adjoint σ ν) (τ : Time)
    (hab : a < b) (hbc : b < c) (p q : ℝ) {φ ψ : Tests}
    (hφ : ∀ i, Measurable (φ i)) (hψ : ∀ i, Measurable (ψ i))
    (h : ∀ i y, φ i y = exp (coefficients p q i * y) * ψ i y) :
    (∫ w, product τ a b c p q φ w ∂(σ.prod ν : Measure Pair)) =
      ∫ w, product τ a b c (-p) (-q) ψ w ∂(σ.prod ν : Measure Pair) := by
  let x : Fin 3 → ℝ := ![a,b,c]
  let G (v : Flat.Images) := exp (energy a b c p q v.2) * detect x ψ v
  have hm : Measurable G := (((continuous_energy a b c p q).comp continuous_snd).measurable.exp).mul
    (measurable_detect x hψ)
  have h₁ := (shift hσ hab hbc p q).2 ν ((measurable_detect x hφ).comp
    (Flat.measurable_along τ))
  have h₂ := (shift hσ hab hbc (-p) (-q)).2 ν ((measurable_detect x hψ).comp
    (Flat.measurable_along τ))
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  have hs := Jump.mean_map (Flat.sign_law hσ ν) (hm.comp
    (Flat.measurable_pin.comp (Flat.measurable_against τ)))
  refine Eq.trans ?_ ((((ha τ).comp hm).integral_eq.trans hs.symm).trans ?_)
  · apply integral_congr_ae
    exact ae_of_all _ fun w => density a b c p q (Flat.along τ w) h
  apply integral_congr_ae
  exact ae_of_all _ (reverse τ a b c p q ψ)

end
end KPZ.ThreeJump
