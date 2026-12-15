module

public import KPZ.Turns.Flat

@[expose] public section

namespace KPZ.Turns

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real PressureBlocks PressureBlocks.Dyad
open scoped Witness

variable {α δ η q M : ℝ} {T : ℕ}

def missed (t : ℝ≥0) (y : ℤ) :=
  (clocks t).real {ω | passageScore 0 y ω = ⊥}

theorem missed_cost {t : ℝ≥0} (ht : 0 < t) (y : ℤ) :
    missed t y * (speed*t) ≤ B t y + beta t * exp 1 := by
  let E := {ω | passageScore 0 y ω = ⊥}
  let Z := fun ω : Slice => exp (1/beta t * ((seed 0 ω:ℝ)-speed*t))
  have he : MeasurableSet E := measurable_unreachable _ _
  have hb := beta_pos t
  have hi : Integrable Z (clocks t) := seed_centered_integrable (one_div_pos.mpr hb).le _
  have h : (∫ ω, E.indicator (fun _ => speed*t) ω ∂clocks t) ≤
      ∫ ω, Q0 t 0 y ω + beta t * Z ω ∂clocks t := by
    apply integral_mono_ae ((integrable_const _).indicator he)
      ((Q0_integrable _ _ _).add (hi.const_mul _))
    filter_upwards [finite_depth t] with ω hd
    have hZ : 0 < Z ω := exp_pos _
    simp only [Pi.add_apply,Q0]
    by_cases hw : ω ∈ E
    · rw [Set.indicator_of_mem hw]
      have hy : passageScore 0 y ω = ⊥ := hw
      rw [show score0 0 y ω = 0 by simp [score0,hy],sub_zero]
      exact le_add_of_nonneg_right (by positivity)
    rw [Set.indicator_of_notMem hw]
    have hh : (seed 0 ω:ℝ)-speed*t ≤ beta t * Z ω := by
      rw [← div_le_iff₀' hb]
      unfold Z
      rw [one_div,← div_eq_inv_mul]
      linarith [add_one_le_exp (((seed 0 ω:ℝ)-speed*t)/beta t)]
    linarith only [hh,score0_le_seed (hd 0) y]
  rw [integral_indicator_const _ he,smul_eq_mul,integral_add (Q0_integrable _ _ _) (hi.const_mul _),
    integral_const_mul] at h
  have hZ : (∫ ω, Z ω ∂clocks t) ≤ exp 1 := seed_cost_mgf ht
  exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_left hZ hb.le) _)

theorem mean_tilt (t : ℝ≥0) (y : ℤ) (p : ℝ) :
    (1-missed t y)*(p*y) ≤ (tiltSpeed p-speed)*t + B t y := by
  let E := {ω | passageScore 0 y ω = ⊥}
  have he : MeasurableSet E := measurable_unreachable _ _
  have h : (∫ ω, Eᶜ.indicator (fun _ => p*y) ω ∂clocks t) ≤
      ∫ ω, tilted p 0 ω - score0 0 y ω ∂clocks t := by
    apply integral_mono_ae ((integrable_const _).indicator he.compl)
      ((tilted_integrable p 0 t).sub (score0_integrable _ _ _))
    filter_upwards [finite_depth t] with ω hd
    simp only [Pi.sub_apply]
    cases hs : passageScore 0 y ω using WithBot.recBotCoe with
    | bot =>
      rw [Set.indicator_of_notMem (show ω ∉ Eᶜ from fun h => h hs)]
      simpa [score0,hs] using (hd 0).tilted_nonneg p
    | coe k =>
      have hω : ω ∈ Eᶜ := by simp [E,hs]
      rw [Set.indicator_of_mem hω,score0_eq hs]
      linarith only [tilt_from_point p (hd 0) hs]
  rw [integral_indicator_const _ he.compl,smul_eq_mul,
    probReal_compl_eq_one_sub he,integral_sub (tilted_integrable _ _ _)
      (score0_integrable _ _ _),score0_mean,sub_zero,← tiltMean] at h
  apply h.trans
  linarith only [tiltMean_le p t]

theorem missed_small (A : Setup α) (T : ℕ) (hδ : 0 < δ) (hM : 0 < M) (hη : 0 < η) :
    ∀ᶠ i : ℕ in atTop, ∀ n : ℕ, δ*2^i ≤ (n:ℝ) → n ≤ T*duration i →
      ∀ y : ℤ, B n y ≤ M*amplitude α i → missed n y ≤ η := by
  obtain ⟨J,hJ⟩ := pow_unbounded_of_one_lt T (show (1:ℕ)<2 by decide)
  let K := M + 2^J*exp 1
  have hK : 0 < K := by unfold K; positivity
  have hv := speed_pos
  filter_upwards [(price_limit A.half).eventually (gt_mem_nhds
    (by positivity : 0 < η*speed*δ/K))] with i hi n hn hn' y hy
  have hn₀ : 0 < (n:ℝ) := lt_of_lt_of_le (by positivity) hn
  have hn₁ : 0 < (n:ℝ≥0) := by exact_mod_cast hn₀
  have hb : beta n ≤ 2^J*amplitude α i := by
    have ht := hn'.trans (duration_expand hJ.le i)
    have ht' : (n:ℝ≥0) ≤ 2^(i+J) := by rw [← coe_duration]; exact_mod_cast ht
    exact (beta_mono hn₁ ht').trans ((beta_le_amplitude _ _).trans (A.growth_bound _ _))
  have hh : K*amplitude α i ≤ η*speed*δ*2^i := by
    rw [price,div_lt_div_iff₀ (by positivity) hK] at hi
    rw [mul_comm]
    exact hi.le
  apply le_of_mul_le_mul_right _ (mul_pos hv hn₀)
  have h := missed_cost hn₁ y
  rw [NNReal.coe_natCast] at h
  unfold K at hh
  linarith only [h,hy,hh,mul_le_mul_of_nonneg_right hb (exp_pos 1).le,
    mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ η*speed)]

end
end KPZ.Turns
