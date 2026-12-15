module

public import KPZ.Barrier.Exponential
public import KPZ.EndpointMoments.Chance
public import KPZ.EndpointMoments.Exponential

@[expose] public section

namespace KPZ.EndpointMoments

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open Calibration Fields Real
noncomputable section

variable {α a : ℝ} {t : ℝ≥0} {x : ℤ} {n : ℕ}

open Barrier

variable {z : ℝ}

theorem integrable_cost (n : ℕ) (x : ℤ) (hz : 0 ≤ z) :
    Integrable (fun ω => exp (z * cost {0} {x} ω)) (grid 1 n) := by
  have hm := cost_measurable (n := n) {0} {x}
  apply (integrable_const (exp (z * (speed*n)))).mono'
    (measurable_const.mul hm).exp.aestronglyMeasurable
  filter_upwards with ω
  rw [norm_of_nonneg (exp_pos _).le]
  exact exp_monotone (mul_le_mul_of_nonneg_left (capped_upper _ _) hz)

theorem window_exponential :
    ∃ z M : ℝ, 0 < z ∧ z ≤ 1 ∧ 0 < M ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (x : ℤ) (a : ℝ), Window n x a →
        (∫ ω, exp (z/a * cost {0} {x} ω) ∂grid 1 n) ≤ M := by
  obtain ⟨C,c,hC,hc,he⟩ := Barrier.endpoint_exponential
  obtain ⟨K,hK,hs⟩ := passage
  obtain ⟨M,hM,hm⟩ := exponential_of_tail hc hC
  have hK' := zero_lt_one.trans_le hK
  let z := min 1 (c / (4*C*K))
  have hz : 0 < z := by unfold z; positivity
  have hz' : z * (4*C*K) ≤ c := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨z,M,hz,min_le_left _ _,hM,?_⟩
  filter_upwards [he,hs] with n he hs x a ha
  have hp := ha.pos
  have hx := ha.distance
  rw [NNReal.coe_natCast] at hx
  have hr := ha.power.trans (le_mul_of_one_le_left hp.le hK)
  rw [NNReal.coe_natCast] at hr
  have hu := he _ hr _ (by linarith [abs_nonneg (x:ℝ)] : |(x:ℝ)| ≤ n) (hs x a ha)
  refine hm (C*(K*a)) (z/a) (by positivity) (by positivity) ?_ (cost {0} {x})
    (cost_measurable _ _) (integrable_cost n x (by positivity)) ?_
  · exact le_trans (le_of_eq (by field_simp)) hz'
  intro k hk
  rw [← mul_assoc,mul_comm k]
  exact hu k hk

theorem grid_exponential :
    ∃ z M : ℝ, 0 < z ∧ z ≤ 1 ∧ 0 < M ∧ ∀ α : ℝ, 45/100 ≤ α → α ≤ 1/2 →
      ∀ n : ℕ, 1 ≤ n → ∀ x : ℤ, |(x:ℝ)| ≤ radius α n / 4 + 8 →
        (∫ ω, exp (z / envelope α n * cost {0} {x} ω) ∂grid 1 n) ≤ M := by
  obtain ⟨z,M,hz,hz',hM,he⟩ := window_exponential
  obtain ⟨N,hN⟩ := eventually_atTop.mp (he.and
    ((tendsto_natCast_atTop_atTop (R := ℝ≥0)).eventually endpoint_window))
  refine ⟨z,max M (exp (speed*N)),hz,hz',by positivity,?_⟩
  intro α hα hα' n hn x hx
  have hn' : 1 ≤ (n:ℝ≥0) := by exact_mod_cast hn
  rcases le_total N n with ht|ht
  · obtain ⟨hs,hW⟩ := hN n ht
    exact (hs x _ (hW α hα hα' x hx)).trans (le_max_left _ _)
  have ha := (beta_one_le n).trans (beta_le_envelope α hn')
  have hu := (div_le_self hz.le ha).trans hz'
  have hv := speed_pos
  have ha' := zero_lt_one.trans_le ha
  have hp : 0 ≤ z / envelope α n := by positivity
  apply le_trans _ (le_max_right _ _)
  refine le_trans (integral_mono (integrable_cost n x hp)
    (integrable_const (exp (speed*N))) ?_) (by simp)
  intro ω
  apply exp_monotone
  exact (mul_le_of_le_one_left (capped_nonneg _ _) hu).trans
    ((capped_upper _ _).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht) hv.le))

end

end KPZ.EndpointMoments
