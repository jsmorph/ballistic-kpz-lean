module

public import KPZ.StationaryTests.Refine
public import KPZ.StationaryTests.Rational

@[expose] public section

namespace KPZ.StationaryTests

open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Equilibrium Profiles Calibration Interpolation KPZDirectedLandscape
open Mixing (phase size)
open StationaryLimit (interval)
open Response (NormBound)
open scoped Intrinsic
noncomputable section

variable {ρ : ProbabilityMeasure Profile} {σ : LineLaw} {m κ : ℕ → ℕ}
  {A W : Curve} {ν : FieldLaw} {ι : Type} {a b d : ℝ} {V : ℝ≥0}

open Mixing (Earlier characteristic)
open Complex (I)

private theorem linear_derivative (hr : Mixing.RegularLaw σ) (a b : ℝ)
    {φ : Line → ℝ} (hφ : Measurable φ) :
    HasDerivAt (fun t : ℝ => characteristic σ (Mixing.extend φ t a b))
      (I * Mixing.weighted σ φ (Mixing.gap a b)) 0 := by
  let X := Mixing.gap a b
  let F := fun (t : ℝ) (f : Line) => phase (φ f + t * X f)
  let F' := fun (t : ℝ) (f : Line) => I * (F t f * ↑(X f))
  have hx : Measurable X := Mixing.measurable_gap a b
  have hm (t) : Measurable (F t) := by unfold F; fun_prop
  have h₀ : Integrable (F 0) (σ : Measure Line) :=
    Mixing.phase_integrable (by fun_prop)
  have hm' : Measurable (F' 0) := by unfold F'; fun_prop
  have hb : ∀ᵐ f ∂(σ : Measure Line), ∀ t ∈ (univ : Set ℝ), ‖F' t f‖ ≤ |X f| := by
    exact ae_of_all _ fun f t _ => by simp [F',F]
  have hi : Integrable (fun f => |X f|) (σ : Measure Line) :=
    ((hr.mem_gap a b).integrable (by norm_num)).abs
  have hd : ∀ᵐ f ∂(σ : Measure Line), ∀ t ∈ (univ : Set ℝ),
      HasDerivAt (fun u => F u f) (F' t f) t := by
    refine ae_of_all _ fun f t _ => ?_
    have h := ((((hasDerivAt_id' t).mul_const (X f)).const_add (φ f)).ofReal_comp.const_mul I).cexp
    rw [one_mul,mul_left_comm] at h
    exact h
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') univ_mem (Eventually.of_forall fun t => (hm t).aestronglyMeasurable)
    h₀ hm'.aestronglyMeasurable hb hi hd).2
  have he : (∫ f, F' 0 f ∂(σ : Measure Line)) = I * Mixing.weighted σ φ X := by
    simp only [F',F,zero_mul,add_zero,integral_const_mul,Mixing.weighted]
  rw [he] at h
  exact h

theorem Separated.mean (h : Separated σ) (hr : Mixing.RegularLaw σ) : Mixing.MeanTest σ := by
  intro a b hab ι _ l r θ hx
  let φ := fun f => ∑ i, θ i * Mixing.gap (l i) (r i) f
  have hp : Earlier a φ := ⟨ι,inferInstance,l,r,θ,hx,rfl⟩
  have hd := linear_derivative hr a b hp.measurable
  have hz := linear_derivative hr a b (measurable_zero : Measurable (0 : Line → ℝ))
  have hm : Mixing.weighted σ 0 (Mixing.gap a b) = 0 := by
    simp [Mixing.weighted,integral_complex_ofReal,hr.mean_gap]
  rw [hm,mul_zero] at hz
  have he : (fun t : ℝ => characteristic σ (Mixing.extend φ t a b)) =
      fun t => characteristic σ φ * characteristic σ (Mixing.extend 0 t a b) := by
    funext t
    rw [h.factor hp hab,show Mixing.extend 0 t a b = (fun f => t * Mixing.gap a b f) by
      ext; simp [Mixing.extend]]
  rw [he] at hd
  have hw := hd.unique (hz.const_mul (characteristic σ φ))
  rw [mul_zero] at hw
  exact (mul_eq_zero.mp hw).resolve_left Complex.I_ne_zero

theorem MeanTest.brownian (h : MeanTest ρ) (hρ : StationarySlopes ρ) : BrownianLimits ρ := by
  intro κ A W σ ν hs
  exact Mixing.brownian hρ hs (h.continuous hρ hs)

theorem SepTest.brownian (h : SepTest ρ) (hρ : StationarySlopes ρ) : BrownianLimits ρ := by
  intro κ A W σ ν hs
  exact Mixing.brownian hρ hs (Separated.mean (h.separated hρ hs) (Mixing.regular hρ hs))

end
end KPZ.StationaryTests
