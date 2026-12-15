module

public import KPZ.ResponseTilt.Weight

@[expose] public section

namespace KPZ.ResponseTilt

open Response Equilibrium MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

variable {V t : ℝ≥0} {ω : Slice} {u p : ℝ} {x : Heights} {i : ℤ} {R : ℕ}

def meanAt (V t : ℝ≥0) (r : Slice → ℕ) (p : ℝ) :=
  ∫ w, gainAt t r p w ∂sampleLaw V t

def term (V t : ℝ≥0) (r : Slice → ℕ) (w : Heights × Slice) :=
  gain walk t 0 w * (linear V r w ^ 2 - 2 * quadratic V r w)

variable {r : Slice → ℕ}

theorem Radius.change (hr : Radius t r) (hV : 0 < V) :
    meanAt V t r = fun p => ∫ w, gain walk t 0 w *
      Real.exp (p * linear V r w - p^2 * quadratic V r w) ∂sampleLaw V t := by
  funext p
  have hi := (gainAt_two hr.measurable V t p).integrable (by norm_num)
  have hj := tilt_integrable (gain_two V t) (measurable_linear V hr.measurable)
    (measurable_quadratic V hr.measurable) (hr.weight V) p
  rw [meanAt,integral_prod_symm _ hi,integral_prod_symm _ hj]
  apply integral_congr_ae
  filter_upwards with ω
  have hG : Measurable (fun x => gain walk t 0 (x,ω)) :=
    (gain_measurable measurable_walk t 0).comp (measurable_id.prodMk measurable_const)
  refine (shift hV (r ω) p hG).trans ?_
  apply integral_congr_ae
  filter_upwards with x
  simp only [linear,quadratic,← mul_div_assoc]
  rw [mul_comm (p^2)]

theorem Radius.deriv (hr : Radius t r) (hV : 0 < V) :
    HasDerivAt (deriv (meanAt V t r)) (∫ w, term V t r w ∂sampleLaw V t) 0 := by
  rw [hr.change hV]
  exact derivative (gain_two V t) (measurable_linear V hr.measurable)
    (measurable_quadratic V hr.measurable) (hr.weight V)

theorem cap (hV : 0 < V) (t : ℝ≥0) (R : ℕ) :
    (∫ w, term V t (fun _ => R) w ∂sampleLaw V t) =
      ∫ w, term V t (fun ω => min R (reach ω)) w ∂sampleLaw V t := by
  have he : meanAt V t (fun _ => R) = meanAt V t (fun ω => min R (reach ω)) := by
    funext p
    apply integral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (regular_ae t)] with w hw
    exact cap_gain hw w.1 t p R
  have hd := (radius_const t R).deriv hV
  rw [he] at hd
  exact hd.unique ((radius_min t R).deriv hV)

end
end KPZ.ResponseTilt
