module

public import KPZ.ThreeJump.Expansion
public import KPZ.ThreeJump.Limit

@[expose] public section

namespace KPZ.ThreeJump

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Jump
noncomputable section

variable {σ : LineLaw} {ν : FieldLaw} {τ : Time}
  {a b c p q r s x y z u R A B C K : ℝ} {w : Pair}

open Asymptotics

private def cubic (τ : Time) (v : ℝ × ℝ) := τ.val/24 * (v.1^3-v.2^3)

private theorem cubic_order (τ : Time) :
    cubic τ =O[𝓝 0] fun v => ‖v‖^3 := by
  apply IsBigO.of_bound (τ.val/24*2)
  filter_upwards with v
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le v) 3
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le v) 3
  rw [cubic,norm_mul,Real.norm_of_nonneg (div_nonneg τ.property.le (by norm_num)),mul_assoc,
    Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg τ.property.le (by norm_num))
  apply (norm_sub_le _ _).trans
  rw [norm_pow,norm_pow]
  linarith only [h₁,h₂]

private theorem cubic_series (τ : Time) (n : ℕ) :
    (fun v => exp (cubic τ v) - series (n/3+1) (cubic τ v)) =o[𝓝 0] fun v => ‖v‖^n := by
  have ht : Tendsto (cubic τ) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (cubic τ) := by unfold cubic; fun_prop
    simpa [cubic] using hc.tendsto 0
  have he := (exp_sub_sum_range_isBigO_pow (n/3+1)).comp_tendsto ht
  have hf := (cubic_order τ).pow (n/3+1)
  simp only [← pow_mul] at hf
  exact (he.trans hf).trans_isLittleO (isLittleO_norm_pow_norm_pow (by omega))

private theorem series_order (h : Normalized σ ν) (hs : Spatial.OutputBound σ ν)
    (ha : Flat.Adjoint σ ν) (τ : Time) (n : ℕ) :
    (fun v : ℝ × ℝ => exp (cubic τ v) - expansion σ ν τ v.1 v.2 n) =O[𝓝 0]
      fun v => ‖v‖^n := by
  obtain ⟨C,hC,hb⟩ := uniform_expansion h hs ha n 1 ⟨τ.val,τ.property.le⟩
  apply IsBigO.of_bound (C*(canonicalHeight τ)^n)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) zero_lt_one] with v hv
  have hv' : ‖v‖ ≤ ((1:ℝ≥0):ℝ) := by
    simpa using (Metric.mem_ball.mp hv).le
  have hp : |v.1| ≤ ‖v‖ := by simpa using norm_fst_le v
  have hq : |v.2| ≤ ‖v‖ := by simpa using norm_snd_le v
  have hd : |(v.1-v.2)/2| ≤ ‖v‖ := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [hp,hq,abs_sub v.1 v.2]
  rw [Real.norm_eq_abs,Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  apply (hb τ le_rfl _ _ (hp.trans hv') (hq.trans hv')).trans
  rw [mul_comm _ (canonicalHeight τ),mul_pow,← mul_assoc]
  have ht := canonicalHeight_pos τ
  gcongr

/-- Equality to every finite total order at the origin.  The right side has
only degrees divisible by three. -/
theorem formal_jump (h : Normalized σ ν) (hs : Spatial.OutputBound σ ν)
    (ha : Flat.Adjoint σ ν) (τ : Time) (n : ℕ) :
    (fun v : ℝ × ℝ => expansion σ ν τ v.1 v.2 (n+1) -
      series (n/3+1) (τ.val/24 * (v.1^3-v.2^3))) =o[𝓝 0] fun v => ‖v‖^n := by
  have he := (series_order h hs ha τ (n+1)).trans_isLittleO
    (isLittleO_norm_pow_norm_pow (Nat.lt_succ_self n))
  apply ((cubic_series τ n).sub he).congr _ (fun _ => rfl)
  intro v
  unfold cubic
  ring

theorem formal_35_1 {W A : ℝ≥0 → ℝ} (h : JointLimit ν W A) (hb : Brownian.Law σ 2)
    (τ : Time) (n : ℕ) :
    (fun v : ℝ × ℝ => expansion σ ν τ v.1 v.2 (n+1) -
      series (n/3+1) (τ.val/24 * (v.1^3-v.2^3))) =o[𝓝 0] fun v => ‖v‖^n := by
  obtain ⟨hn,hs,ha⟩ := limit_assumptions h hb
  exact formal_jump hn hs ha τ n

end
end KPZ.ThreeJump
