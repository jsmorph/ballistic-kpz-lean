module

public import KPZ.StationaryLimit.Tests
public import KPZ.StationaryLimit.Finite

@[expose] public section

namespace KPZ.StationaryLimit

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal
open Equilibrium Profiles
open Response (stationaryLaw)
noncomputable section

variable {ρ : ProbabilityMeasure Profile} {σ : LineLaw} {V : ℝ≥0}

open Mixing (phase)

structure Conclusions (ρ : ProbabilityMeasure Profile) (V : ℝ≥0) (σ : LineLaw) : Prop where
  mean_test : ∀ {ι : Type} [Fintype ι] {a b : ℝ}, a < b →
    ∀ l r θ : ι → ℝ, (∀ i, l i ≤ a ∧ r i ≤ a) →
      Tendsto (fun m => ∫ w, phase (∑ i, θ i * interval ρ m (l i) (r i) w) *
        (interval ρ m a b w : ℂ) ∂(ρ : Measure Profile)) atTop (𝓝 0)
  sep_test : ∀ {ι : Type} [Fintype ι] (l r θ : ι → ℝ),
    (∀ i, l i ≤ r i) → (Pairwise fun i j => r i ≤ l j ∨ r j ≤ l i) →
      Tendsto (fun m => (∫ w, phase (∑ i, θ i * interval ρ m (l i) (r i) w)
        ∂(ρ : Measure Profile)) -
        ∏ i, ∫ w, phase (θ i * interval ρ m (l i) (r i) w) ∂(ρ : Measure Profile))
        atTop (𝓝 0)
  second : ∃ δ : ℝ, 0 < δ ∧
    (fun m : ℕ => (∫ w, value m w ^ 2 ∂(ρ : Measure Profile)) - V*m) =O[atTop]
      (fun m : ℕ => (m:ℝ)^(1-δ))
  distribution : TendstoInDistribution rescaled atTop (dilation √(V:ℝ) 1)
    (fun _ => (ρ : Measure Profile)) (σ : Measure Line)
  finite : ∀ {ι : Type} [Fintype ι] (m : ℕ) (x : ι → ℝ) (p : ι → ℕ),
    Integrable (fun w => ∏ i, rescaled m w (x i) ^ p i) (ρ : Measure Profile)
  finite_floor : ∀ {ι : Type} [Fintype ι] (m : ℕ) (x : ι → ℝ) (p : ι → ℕ),
    Integrable (fun w => ∏ i, (value ⌊m*x i⌋ w / √m) ^ p i) (ρ : Measure Profile)
  finite_limit : ∀ {ι : Type} [Fintype ι] (x : ι → ℝ) (p : ι → ℕ),
    Integrable (fun f : Line => ∏ i, (√(V:ℝ)*f (x i)) ^ p i) (σ : Measure Line)
  moments : ∀ {ι : Type} [Fintype ι] (x : ι → ℝ) (p : ι → ℕ),
    Tendsto (fun m => ∫ w, ∏ i, rescaled m w (x i) ^ p i ∂(ρ : Measure Profile)) atTop
      (𝓝 (∫ f, ∏ i, (√(V:ℝ) * f (x i)) ^ p i ∂(σ : Measure Line)))
  floor_moments : ∀ {ι : Type} [Fintype ι] (x : ι → ℝ) (p : ι → ℕ),
    Tendsto (fun m : ℕ => ∫ w, ∏ i, (value ⌊m*x i⌋ w / √m) ^ p i ∂(ρ : Measure Profile))
      atTop (𝓝 (∫ f, ∏ i, (√(V:ℝ) * f (x i)) ^ p i ∂(σ : Measure Line)))
  c_limit : Tendsto (fun m : ℕ => c ρ m / √m) atTop (𝓝 √(2*(V:ℝ)/π))
  c_variance : Tendsto (fun m : ℕ => π * (c ρ m)^2 / (2*m)) atTop (𝓝 (V:ℝ))
  c_regular : ∀ {u : ℝ}, 0 < u → Tendsto (fun m : ℕ => c ρ ⌊u*m⌋₊ / c ρ m) atTop (𝓝 √u)

theorem conclusions (hρ : StationarySlopes ρ) (hV : 0 < V)
    (ht : Tendsto (fun m : ℕ => variance (Response.walk m) (stationaryLaw ρ) / m)
      atTop (𝓝 (V:ℝ))) (hb : Brownian.Law σ 1) :
    Conclusions ρ V σ := by
  have hv := variance_rate hρ ht
  have he : Brownian.Law (σ.map (dilation √(V:ℝ) 1)) V :=
    scale_law hb (by rw [NNReal.coe_one,mul_one,sq_sqrt V.coe_nonneg])
  have hmap {ι : Type} [Fintype ι] (x : ι → ℝ) (p : ι → ℕ) :
      (∫ f, ∏ i, f (x i) ^ p i ∂(σ.map (dilation √(V:ℝ) 1) : Measure Line)) =
      ∫ f, ∏ i, (√(V:ℝ) * f (x i)) ^ p i ∂(σ : Measure Line) := by
    rw [ProbabilityMeasure.toMeasure_map,integral_map (continuous_dilation _ _).aemeasurable
      (show Continuous (fun f : Line => ∏ i, f (x i) ^ p i) by fun_prop).aestronglyMeasurable]
    simp only [dilation_apply,one_mul]
  refine ⟨mean_test hρ hV hv,sep_test hρ hV hv,second hv,distribution hρ hV hv hb,
    finite hρ,finite_floor hρ,finite_limit hρ hV hv hb,?_,?_,
    c_limit hρ hV hv,c_variance hρ hV hv,c_regular hρ hV hv⟩
  · intro ι _ x p
    rw [← hmap x p]
    exact moments hρ hV hv he x p
  intro ι _ x p
  rw [← hmap x p]
  exact floor_moments hρ hV hv he x p

theorem theorem_32_1 :
    ∃ V : ℝ≥0, 0 < V ∧ ∃ σ : LineLaw, Brownian.Law σ 1 ∧
      ∀ ρ, StationarySlopes ρ → Conclusions ρ V σ := by
  obtain ⟨V,_,_,_,_,hV,_,_,_,_,_,_,_,h,_⟩ := fixed_units
  obtain ⟨σ,hσ⟩ := standard
  exact ⟨V,hV,σ,hσ,fun ρ hρ => conclusions hρ hV (h ρ hρ) hσ⟩

end
end KPZ.StationaryLimit
