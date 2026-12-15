module

public import KPZ.Delay.Uniform.Stationary

@[expose] public section

namespace KPZ.Delay

open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Response Equilibrium
noncomputable section

variable {ρ : ProbabilityMeasure Profile}

open KPZ.Brownian (varianceAt)

/-- Second moment of the difference of two free-terminal scores in the same clocks. -/
def Vt (T : ℝ≥0) (d : ℕ) : ℝ :=
  ∫ ω, ((seed 0 ω : ℝ) - seed d ω)^2 ∂clocks T

def V (ρ : ProbabilityMeasure Profile) (d : ℕ) : ℝ :=
  ∫ w, (pin w d : ℝ)^2 ∂(ρ : Measure Profile)

theorem increment_law (T : ℝ≥0) (d : ℕ) :
    IdentDistrib (fun ω => (seed 0 ω : ℝ) - seed d ω)
      (fun ω => (height 0 ω : ℝ) - height d ω) (clocks T) (clocks T) := by
  have h : IdentDistrib id reverse (clocks T) (clocks T) :=
    ⟨measurable_id.aemeasurable,(reverse_clocks T).measurable.aemeasurable,
      (MeasurePreserving.id _).map_eq.trans (reverse_clocks T).map_eq.symm⟩
  rw [height_reversal,height_reversal]
  exact h.comp (show Measurable (fun ω => (seed 0 ω : ℝ) - seed d ω) by fun_prop)

theorem Vt_flat (T : ℝ≥0) (d : ℕ) :
    Vt T d = ∫ ω, ((height 0 ω : ℝ) - height d ω)^2 ∂clocks T := by
  exact ((increment_law T d).comp (show Measurable (fun x : ℝ => x^2) by fun_prop)).integral_eq

theorem V_eq (ρ : ProbabilityMeasure Profile) (d : ℕ) :
    V ρ d = varianceAt ρ d := by
  unfold varianceAt spatialMoment stationaryLaw
  rw [integral_map measurable_realSlopes.aemeasurable
    ((measurable_walk (d:ℤ)).pow_const 2).aestronglyMeasurable]
  simp only [V,walk_realSlopes]
  rfl

theorem Vt_step (T : ℝ≥0) (d : ℕ) :
    Vt T (d+1) - Vt T d = flatStep T (flatLevel 0) d := by
  rw [flatStep,← Nat.cast_one (R := ℤ),← Nat.cast_add]
  rfl

private theorem divided {x y z : ℝ} (hx : 0 ≤ x)
    (h : y ≤ (log (2+x))^2 * z) : y / (log (2+x))^2 ≤ z :=
  (div_le_iff₀' (sq_pos_of_pos (log_pos (by linarith : 1 < 2+x)))).mpr h

/-- Theorem 25.1.  Both time parameters range over the nonnegative reals. -/
theorem theorem_25_1 (hρ : StationarySlopes ρ) :
    (∀ T : ℝ≥0, ∀ d : ℕ, 1 ≤ d → Vt T d ≤ Vt T (d+1)) ∧
    ∃ c K : ℝ, 0 < c ∧ 1 ≤ K ∧
      (∀ n T : ℝ≥0, K ≤ n → K*n ≤ (T:ℝ) → ∀ d : ℕ, 1 ≤ d → (d:ℝ) ≤ spatialWidth n →
        c / (log (2+(T:ℝ)))^2 ≤ Vt T (d+1) - Vt T d) ∧
      (∀ᶠ d : ℕ in atTop, c / (log (2+(d:ℝ)))^2 ≤ V ρ (d+1) - V ρ d) ∧
      (∀ᶠ d : ℕ in atTop, c*d / (log (2+(d:ℝ)))^2 ≤ V ρ d) ∧
      (∀ᶠ n : ℝ≥0 in atTop, c*spatialWidth n / (log (2+(n:ℝ)))^2 ≤ beta n^2) := by
  obtain ⟨a,K,ha,hK,hf⟩ := Uniform.finite
  obtain ⟨b,hb,hg⟩ := Uniform.stationary hρ
  obtain ⟨u,hu,hv⟩ := variance_lower hρ
  obtain ⟨v,hv',hw⟩ := width_lower
  let c := min (min a b) (min u v)
  have hc : c ≤ a ∧ c ≤ b := le_min_iff.mp (min_le_left _ _)
  have hc' : c ≤ u ∧ c ≤ v := le_min_iff.mp (min_le_right _ _)
  refine ⟨?_,c,K,by unfold c; positivity,hK,?_,?_,?_,?_⟩
  · intro T d hd
    rw [← sub_nonneg,Vt_step]
    exact Uniform.step_nonneg _ (by exact_mod_cast hd)
  · intro n T hn ht d hd hdn
    rw [Vt_step]
    exact divided T.coe_nonneg (hc.1.trans (hf n T hn ht d hd hdn))
  · filter_upwards [hg] with d h
    rw [V_eq,V_eq]
    exact divided (Nat.cast_nonneg _) (hc.2.trans h)
  · filter_upwards [hv,eventually_ge_atTop 1] with d h hd
    rw [V_eq]
    apply divided (Nat.cast_nonneg _)
    have hp : 1 ≤ (d:ℝ) := by exact_mod_cast hd
    refine ((mul_le_mul_of_nonneg_right hc'.1 (Nat.cast_nonneg d)).trans h).trans ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (log_nonneg hp)
      (log_le_log (zero_lt_one.trans_le hp) (by linarith)) 2) (KPZ.Brownian.nonneg _ _)
  filter_upwards [hw,eventually_gt_atTop 0] with n h hn
  apply divided n.coe_nonneg
  rw [mul_comm _ (beta n^2)]
  exact (mul_le_mul_of_nonneg_right hc'.2 (spatialWidth_pos hn).le).trans h

end
end KPZ.Delay
