module

public import KPZ.PressureBlocks.Impossible
public import KPZ.Fields.InitialGrowth

@[expose] public section

namespace KPZ.PressureBlocks

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields Fields.Contact Real

variable {α ρ K A : ℝ}

theorem central_bound (hl : 0 < loss (1/4)) (hα : 0 < α) (hα' : α ≤ 1) :
    ∃ ρ K : ℝ, 0 < ρ ∧ ρ ≤ 1/2 ∧ 1 ≤ K ∧ ∀ (T : ℕ) (A : ℝ),
      (∀ s : ℕ, 0 < s → s ≤ T → K*beta s ≤ A*(s:ℝ)^α) →
      ∀ s : ℕ, 0 < s → s ≤ T → ∀ x : ℤ,
        |(x:ℝ)| ≤ ρ*s*width (A*(s:ℝ)^α/s) → B s x ≤ A*(s:ℝ)^α := by
  obtain ⟨ρ,hρ,hρ',K,hK,h⟩ := Failure.impossible hl hα
  refine ⟨ρ,K,hρ,hρ',hK,?_⟩
  intro T A hT s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs hs' x hx
    have hA : K ≤ A := by
      have hp := (le_mul_of_one_le_right (zero_le_one.trans hK) (beta_one_le _)).trans
        (hT 1 Nat.one_pos (hs.trans_le hs'))
      simpa using hp
    by_contra! he
    exact h ⟨K,A,s,x,hα,hα',hρ,hρ',hK,hA,hs,hT _ hs hs',
      fun i hi hi' => ih i hi' hi (hi'.le.trans hs'),hx,he⟩ rfl

def coefficient (α K : ℝ) (i : ℕ) := 2*K*amplitude α i / ((2:ℝ)^i)^α

theorem coefficient_pos (α : ℝ) (hK : 0 < K) (i : ℕ) : 0 < coefficient α K i := by
  unfold coefficient
  have := amplitude_pos α i
  positivity

theorem coefficient_scale (hK : 0 < K) (hα : 0 < α) (i s : ℕ) (hs : 0 < s)
    (hs' : s ≤ 2^i) : K*beta s ≤ coefficient α K i*(s:ℝ)^α := by
  let j := Nat.log 2 s
  have hj : j ≤ i := (Nat.log_mono_right hs').trans
    (Nat.log_pow (show 1 < 2 by norm_num) i).le
  have hh : 2^j ≤ s := Nat.pow_log_le_self _ hs.ne'
  have hs₂ : (s:ℝ≥0) ≤ 2*(2:ℝ≥0)^j := by
    rw [← pow_succ']
    exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) s).le
  have hb : beta s ≤ 2*amplitude α j :=
    (beta_mono (by positivity) hs₂).trans ((beta_doubling (by positivity)).trans
      (mul_le_mul_of_nonneg_left (beta_le_amplitude _ _) (by norm_num)))
  apply (mul_le_mul_of_nonneg_left hb hK.le).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity)
    (show (2:ℝ)^j ≤ s by exact_mod_cast hh) hα.le) (coefficient_pos _ hK _).le)
  have he (k : ℕ) : ((2:ℝ)^k)^α = (2^α)^k := by
    rw [← rpow_natCast_mul (by norm_num),mul_comm (k:ℝ),rpow_mul_natCast (by norm_num)]
  have hg := growth α j (i-j)
  rw [Nat.add_sub_of_le hj] at hg
  rw [coefficient,he,he,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have hpow : ((2:ℝ)^α)^i = (2^α)^(i-j) * (2^α)^j := by
    rw [← pow_add,Nat.sub_add_cancel hj]
  rw [hpow]
  linarith only [mul_le_mul_of_nonneg_left hg (show 0 ≤ K*((2:ℝ)^α)^j by positivity)]

theorem coefficient_width (hK : 1 ≤ K) (hα' : α ≤ 1) (i s : ℕ) (hs : 0 < s)
    (hs' : s ≤ 2^i) : angle α i ≤ width (coefficient α K i*(s:ℝ)^α/s) := by
  have hK' := zero_lt_one.trans_le hK
  have hc := coefficient_pos α hK' i
  apply width_mono (price_pos _ _).le (Set.mem_Ici.mpr (by positivity))
  have hp := rpow_le_rpow_of_nonpos (show 0 < (s:ℝ) by positivity)
    (show (s:ℝ) ≤ 2^i by exact_mod_cast hs') (sub_nonpos.mpr hα')
  rw [rpow_sub (by positivity),rpow_sub (by positivity),rpow_one,rpow_one] at hp
  rw [mul_div_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left hp hc.le)
  rw [← mul_div_assoc,coefficient,div_mul_cancel₀ _ (by positivity),price]
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (amplitude_pos _ _).le
    (by linarith)) (by positivity)

theorem dyadic_centers (hl : 0 < loss (1/4)) (hα : 0 < α) (hα' : α ≤ 1) :
    ∃ ρ D : ℝ, 0 < ρ ∧ 0 < D ∧ ∀ i s : ℕ, 0 < s → s ≤ 2^i →
      ∀ x : ℤ, |(x:ℝ)| ≤ ρ*s*angle α i →
        B s x ≤ D*amplitude α i*((s:ℝ)/2^i)^α := by
  obtain ⟨ρ,K,hρ,_,hK,h⟩ := central_bound hl hα hα'
  have hK' := zero_lt_one.trans_le hK
  refine ⟨ρ,2*K,hρ,by positivity,?_⟩
  intro i s hs hs' x hx
  have hw := hx.trans (mul_le_mul_of_nonneg_left (coefficient_width hK hα' i s hs hs')
    (by positivity))
  apply (h _ _ (coefficient_scale hK' hα i) _ hs hs' _ hw).trans
  rw [coefficient,Real.div_rpow (Nat.cast_nonneg _) (by positivity),
    div_mul_eq_mul_div,← mul_div_assoc]

theorem mean_deficit (t : ℝ≥0) : speed*t-mean t ≤ B t 0 := by
  have hh : (∫ ω, score0 0 0 ω ∂clocks t) ≤ ∫ ω, (seed 0 ω:ℝ) ∂clocks t := by
    apply integral_mono_ae (score0_integrable _ _ _) (seed_integrable _ _)
    filter_upwards [finite_depth t] with ω hd
    exact score0_le_seed (hd _) _
  rw [mean_seed,score0_mean,sub_zero] at hh
  linarith

theorem mean_bound (hl : 0 < loss (1/4)) (hα : 0 < α) (hα' : α ≤ 1) : MeanBound α := by
  obtain ⟨ρ,D,hρ,hD,h⟩ := dyadic_centers hl hα hα'
  refine ⟨D,hD,Eventually.of_forall fun i => ?_⟩
  have ha := angle_pos α i
  have hh := h i (2^i) (by positivity) le_rfl 0 (by rw [Int.cast_zero,abs_zero]; positivity)
  have he := (mean_deficit ((2^i:ℕ):ℝ≥0)).trans hh
  push_cast at he
  simpa [div_self (by positivity : (2:ℝ)^i ≠ 0)] using he

end
end KPZ.PressureBlocks
