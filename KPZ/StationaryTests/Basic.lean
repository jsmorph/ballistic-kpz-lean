module

public import KPZ.StationaryLimit.Increment
public import KPZ.StationaryLimit.Complex
public import KPZ.Mixing.Gaussian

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

def weighted [Fintype ι] (ρ : ProbabilityMeasure Profile) (m : ℕ) (a b : ℝ) (l r θ : ι → ℝ) :=
  ∫ w, phase (∑ i, θ i * interval ρ m (l i) (r i) w) *
    (interval ρ m a b w : ℂ) ∂(ρ : Measure Profile)

def error [Fintype ι] (ρ : ProbabilityMeasure Profile) (m : ℕ) (l r θ : ι → ℝ) :=
  (∫ w, phase (∑ i, θ i * interval ρ m (l i) (r i) w) ∂(ρ : Measure Profile)) -
    ∏ i, ∫ w, phase (θ i * interval ρ m (l i) (r i) w) ∂(ρ : Measure Profile)

/-- Equation (mean-test) for nonempty finite families of earlier rational intervals. -/
def MeanTest (ρ : ProbabilityMeasure Profile) : Prop :=
  ∀ a b : ℚ, a < b → ∀ {ι : Type} [Fintype ι] [Nonempty ι] (l r θ : ι → ℚ),
    (∀ i, l i ≤ r i ∧ r i < a) →
      Tendsto (fun m => weighted ρ m a b (fun i => l i) (fun i => r i) (fun i => θ i))
        atTop (𝓝 0)

/-- Equation (sep-test) for finite families at strictly positive pairwise distances. -/
def SepTest (ρ : ProbabilityMeasure Profile) : Prop :=
  ∀ {ι : Type} [Fintype ι] (l r θ : ι → ℚ), (∀ i, l i ≤ r i) →
    (Pairwise fun i j => r i < l j ∨ r j < l i) →
      Tendsto (fun m => error ρ m (fun i => l i) (fun i => r i) (fun i => θ i))
        atTop (𝓝 0)

def BrownianLimits (ρ : ProbabilityMeasure Profile) : Prop :=
  ∀ {κ : ℕ → ℕ} {A W : Curve} {σ : LineLaw} {ν : FieldLaw},
    Converges ρ κ A W σ ν → ∃ V : ℝ≥0, 0 < V ∧ Brownian.Law σ V

def BoundedRates (ρ : ProbabilityMeasure Profile) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ ∀ {κ : ℕ → ℕ} {A W : Curve} {σ : LineLaw} {ν : FieldLaw} {V : ℝ≥0},
    Converges ρ κ A W σ ν → Brownian.Law σ V → c ≤ V ∧ (V:ℝ) ≤ C

def Separated (σ : LineLaw) : Prop :=
  ∀ {ι : Type} [Fintype ι] (l r θ : ι → ℝ), (∀ i, l i < r i) →
    (Pairwise fun i j => r i ≤ l j ∨ r j ≤ l i) →
      (∫ f, phase (∑ i, θ i * Mixing.gap (l i) (r i) f) ∂(σ : Measure Line)) =
        ∏ i, ∫ f, phase (θ i * Mixing.gap (l i) (r i) f) ∂(σ : Measure Line)

theorem bounded_rates (hρ : StationarySlopes ρ) : BoundedRates ρ := by
  obtain ⟨c,hc,hlo⟩ := lower_limit hρ Fields.beta_upper_growth
  obtain ⟨C,_,hhi⟩ := upper hρ (show (1:ℝ≥0∞) ≤ 2 by norm_num) (by norm_num)
  refine ⟨c^2,C^2,by positivity,?_⟩
  intro κ A W σ ν V hl hb
  have hr := Mixing.regular hρ hl
  have hh := hlo hl unitTime
  have hu := hhi hl unitTime
  rw [hl.height_unit,hl.width_unit,mul_one] at hh hu
  have ht : Mixing.second σ 1 = V := hb.unit hr
  rw [← ht]
  refine ⟨(pow_le_pow_left₀ hc.le hh 2).trans (hr.size_sq 1),?_⟩
  have hz : NormBound (σ : Measure Line) (fun f => f 1) 2 C := by
    apply hu.mono_ae (continuous_eval_const _).aestronglyMeasurable
    exact ae_of_all _ fun f => (le_maximum f (by norm_num : |(1:ℝ)| ≤ 1)).trans (le_abs_self _)
  exact hz.square_integral.2

end
end KPZ.StationaryTests
