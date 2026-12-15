module

public import KPZ.StationaryLimit.Increment
public import KPZ.StationaryLimit.Complex

@[expose] public section

namespace KPZ.StationaryLimit

open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Equilibrium Calibration Fields Profiles Interpolation
open Response (VarianceRate stationaryLaw NormBound)
noncomputable section

variable {ρ : ProbabilityMeasure Profile} {σ : LineLaw} {V D : ℝ≥0} {m : ℕ}

open Mixing (phase norm_phase)

variable {ι : Type} [Fintype ι] {a b : ℝ}

/-- Equation (mean-test), allowing real endpoints, frequencies and overlaps in the past. -/
theorem mean_test (hρ : StationarySlopes ρ) (hV : 0 < V) (hv : VarianceRate (stationaryLaw ρ) V)
    (hab : a < b) (l r θ : ι → ℝ) (hl : ∀ i, l i ≤ a ∧ r i ≤ a) :
    Tendsto (fun m => ∫ w, phase (∑ i, θ i * interval ρ m (l i) (r i) w) *
      (interval ρ m a b w : ℂ) ∂(ρ : Measure Profile)) atTop (𝓝 0) := by
  obtain ⟨σ,hσ⟩ := brownian V
  have ht := interval_limit hρ hV hv hσ (fun i : Option ι => i.elim a l)
    (fun i : Option ι => i.elim b r)
  let F (v : Option ι → ℝ) := phase (∑ i, θ i * v (some i)) * (v none : ℂ)
  have hd := ht.continuous_comp (show Continuous F by unfold F; fun_prop)
  obtain ⟨C,hC⟩ := interval_bound hρ hV hv a b
  rw [← brownian_mean hσ hab (factor V) l r θ hl]
  refine weak_complex (C := C) hd ?_
  filter_upwards [hC] with m h
  simpa only [F,Function.comp_apply,norm_mul,norm_phase,one_mul,Complex.norm_real,
    Real.norm_eq_abs,Option.elim_none] using h.abs

/-- Equation (sep-test), also allowing adjacent intervals and real frequencies. -/
theorem sep_test (hρ : StationarySlopes ρ) (hV : 0 < V) (hv : VarianceRate (stationaryLaw ρ) V)
    (l r θ : ι → ℝ) (hl : ∀ i, l i ≤ r i) (hp : Pairwise fun i j => r i ≤ l j ∨ r j ≤ l i) :
    Tendsto (fun m => (∫ w, phase (∑ i, θ i * interval ρ m (l i) (r i) w)
      ∂(ρ : Measure Profile)) -
      ∏ i, ∫ w, phase (θ i * interval ρ m (l i) (r i) w) ∂(ρ : Measure Profile))
      atTop (𝓝 0) := by
  obtain ⟨σ,hσ⟩ := brownian V
  have ht := interval_limit hρ hV hv hσ l r
  have hs := weak_phase (ht.continuous_comp
    (show Continuous (fun v : ι → ℝ => ∑ i, θ i * v i) by fun_prop))
  have hi (i : ι) := weak_phase (ht.continuous_comp
    (show Continuous (fun v : ι → ℝ => θ i * v i) by fun_prop))
  have h := hs.sub (tendsto_finsetProd Finset.univ (fun i _ => hi i))
  simp only [Function.comp_apply,brownian_separated hσ (factor V) l r θ hl hp,sub_self] at h
  exact h

end
end KPZ.StationaryLimit
