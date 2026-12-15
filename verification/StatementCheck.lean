import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped NNReal

namespace StatementCheck

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

def clocks (N : ℤ → ℝ≥0 → Ω → ℕ) (P : Measure Ω) : Prop :=
  (∀ i t, Measurable (N i t)) ∧
  (∀ᵐ ω ∂P, ∀ i, N i 0 ω = 0) ∧
  (∀ᵐ ω ∂P, ∀ i, Monotone (fun t => N i t ω)) ∧
  (∀ᵐ ω ∂P, ∀ i (t : ℝ≥0), ∀ᶠ u in 𝓝[>] t, N i u ω = N i t ω) ∧
  iIndepFun (fun i ω t => N i t ω) P ∧
  (∀ i, HasIndepIncrements (N i) P) ∧
  ∀ i, ∀ {s t : ℝ≥0}, s ≤ t →
    MeasurePreserving (fun ω => N i t ω - N i s ω) P (poissonMeasure (t-s))

def dynamics (N : ℤ → ℝ≥0 → ℕ) (f : ℤ → ℝ → ℕ) : Prop :=
  (∀ i t, t ≤ 0 → f i t = 0) ∧
  (∀ i t, ∀ᶠ s in 𝓝[>] t, f i s = f i t) ∧
  ∀ i t, 0 < t → ∀ᶠ s in 𝓝[<] t, f i t =
    if N i s.toNNReal < N i t.toNNReal then
      max (max (f (i-1) s) (f i s + 1)) (f (i+1) s)
    else f i s

abbrev Upper (n : ℕ) := {p : Fin (n+1) × Fin (n+1) // p.1 ≤ p.2}

def G {n : ℕ} (x : Upper n → ℝ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  Matrix.of fun i j => x ⟨(min i j,max i j), (min_le_left i j).trans (le_max_left i j)⟩

def ClocksExist : Prop := ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (_ : IsProbabilityMeasure P) (N : ℤ → ℝ≥0 → Ω → ℕ), clocks N P

def FlatDeposition.{u} : Prop :=
    ∃ (v a : ℝ) (ν : ProbabilityMeasure ℝ), 0 < v ∧ 0 < a ∧
      0 < variance id (ν : Measure ℝ) ∧
      TendstoInDistribution (fun m (g : Upper m → ℝ) =>
        ((m:ℝ)+1)^(1/6:ℝ) * (sSup (spectrum ℝ (G g)) - 2*Real.sqrt (m+1)))
        atTop id (fun m => Measure.pi fun p : Upper m =>
          gaussianReal 0 (if p.val.1 = p.val.2 then 2 else 1)) (ν : Measure ℝ) ∧
      (∀ k : ℕ, Integrable (fun x : ℝ => x^k) (ν : Measure ℝ)) ∧
      (∀ p : ℝ, 0 ≤ p → Integrable (fun x : ℝ => |x|^p) (ν : Measure ℝ)) ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        (N : ℤ → ℝ≥0 → Ω → ℕ), clocks N P →
      ∃ h : ℤ → ℝ → Ω → ℕ,
        (∀ᵐ ω ∂P, ∀ f : ℤ → ℝ → ℕ, dynamics (fun i t => N i t ω) f ↔
          f = fun i t => h i t ω) ∧
        (∀ᵐ ω ∂P, Tendsto (fun t : ℝ => (h 0 t ω : ℝ)/t) atTop (𝓝 v)) ∧
        let X := fun (t : ℝ≥0) (ω : Ω) => ((h 0 t ω : ℝ)-v*t)/(t:ℝ)^(1/3:ℝ)
        TendstoInDistribution X atTop (fun x => a*x) (fun _ => P) (ν : Measure ℝ) ∧
        (∀ t (k : ℕ), Integrable (fun ω => X t ω ^ k) P) ∧
        (∀ t (p : ℝ), 0 ≤ p → Integrable (fun ω => |X t ω|^p) P) ∧
        (∀ k : ℕ, Tendsto (fun t => ∫ ω, X t ω ^ k ∂P)
          atTop (𝓝 (a^k * ∫ x, x^k ∂(ν : Measure ℝ)))) ∧
        (∀ p : ℝ, 0 ≤ p → Tendsto (fun t => ∫ ω, |X t ω|^p ∂P)
          atTop (𝓝 (a^p * ∫ x, |x|^p ∂(ν : Measure ℝ)))) ∧
        (fun t : ℝ≥0 => (∫ ω, (h 0 t ω : ℝ) ∂P) -
          (v*t+a*(∫ x, x ∂(ν : Measure ℝ))*(t:ℝ)^(1/3:ℝ)))
          =o[atTop] (fun t : ℝ≥0 => (t:ℝ)^(1/3:ℝ)) ∧
        (fun t : ℝ≥0 => variance (fun ω => (h 0 t ω : ℝ)) P) ~[atTop]
          (fun t => a^2*variance id (ν : Measure ℝ)*(t:ℝ)^(2/3:ℝ))

end
end StatementCheck
