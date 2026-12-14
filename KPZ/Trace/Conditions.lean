module

public import KPZ.Trace.Separation

@[expose] public section

namespace KPZ.Trace

open MeasureTheory Real Set Penalty KPZ.Lattice Filter Topology
noncomputable section

open Savings
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {f : Filter ℕ} {μ : ℕ → Measure Ω}
  [∀ n, IsProbabilityMeasure (μ n)] {Z : ℕ → Point → Ω → ℝ}
  {W : ℕ → ℝ} {w : ℕ → ℕ → Ω → List Point} {D b R : ℕ} {G C M : ℝ}

def SmallTail (f : Filter ℕ) (μ : ℕ → Measure Ω) (Z : ℕ → Point → Ω → ℝ)
    (w : ℕ → ℕ → Ω → List Point) :=
  ∀ d > (0:ℝ), ∀ η > (0:ℝ), ∀ᶠ A : ℝ in atTop, ∀ᶠ n in f, ∀ᶠ N : ℕ in atTop,
    (μ n).real {ω | d*N < ((w n N ω).map (fun y => high A (Z n y ω))).sum} ≤ η

def InTube (f : Filter ℕ) (μ : ℕ → Measure Ω) (w : ℕ → ℕ → Ω → List Point)
    (D b : ℕ) (G : ℝ) (W : ℕ → ℝ) :=
  ∀ η > (0:ℝ), ∀ᶠ n in f, ∀ᶠ N : ℕ in atTop, ∃ S : Finset Point,
    (S.card:ℝ) ≤ G*W n*N ∧
      (μ n).real {ω | ¬ (Valid 0 (D*N) b (w n N ω) ∧ (w n N ω).toFinset ⊆ S)} ≤ η

def Covered (f : Filter ℕ) (μ : ℕ → Measure Ω) (Z : ℕ → Point → Ω → ℝ)
    (w : ℕ → ℕ → Ω → List Point) (W : ℕ → ℝ) :=
  ∀ (K : ℕ), 0 < K → ∀ F : ℝ, 1 ≤ F → ∀ U > (0:ℝ), ∀ η > (0:ℝ),
    ∃ (H : ℝ≥0) (τ δ : ℝ) (A : ℕ), 0 ≤ τ ∧ 0 < δ ∧ ∀ᶠ n in f,
      ∀ r : ℕ, 0 < r → A ≤ r → (r:ℝ) ≤ U*W n → Frequent (μ n) (Z n) δ r →
      ∀ᶠ N : ℕ in atTop, ∃ (k : ℕ) (g : Signs k → ℝ → ℝ),
        (k:ℝ) ≤ 1 + N / ((K:ℝ)*r) ∧ (∀ σ, LipschitzWith H (g σ)) ∧
        (μ n).real {ω | ¬∃ σ, Cover (coords true (g σ)) τ 0
          ((N:ℝ)/F^2) (2*N) (w n N ω).toFinset} ≤ η

end
end KPZ.Trace
