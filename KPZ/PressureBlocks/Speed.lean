module

public import KPZ.PressureBlocks.Cells

@[expose] public section

namespace KPZ.PressureBlocks

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Witness Real
open scoped Witness

variable {w : ℤ} {n : ℕ} {z p b : ℝ}

theorem RowBound.tilt_exp (h : RowBound n w z (z*p*w) b) (hw : 0 < w) (hz : 0 ≤ z)
    (hp : 0 ≤ p) (k : ℕ) :
    (∫ ω, exp (z*tilted p 0 ω) ∂clocks (k*n:ℕ)) ≤ exp (k*(z*speed*n+b)) := by
  rw [← ENNReal.ofReal_le_ofReal_iff (exp_pos _).le,
    ofReal_integral_eq_lintegral_ofReal (tilted_exp_integrable _ _ _ hz)
      (Eventually.of_forall fun _ => (exp_pos _).le)]
  let F (r : History) := factor (z*tiltBest p r 0)
  have hF : Increasing F := fun _ _ hs => factor_mono
    (mul_le_mul_of_nonneg_left (tiltBest_mono p hs 0) hz)
  apply le_trans (b := ∫⁻ ω, ⨆ D, F (ω D) ∂clocks (k*n:ℕ))
  · apply lintegral_mono_ae
    filter_upwards [finite_depth _,clocks_consistent _] with ω hd hc
    obtain ⟨D,hD⟩ := ((hd 0).tilted_stabilizes hc).exists
    apply le_iSup_of_le D
    dsimp only [F]
    rw [hD p]
    exact le_rfl
  rw [lintegral_sup_history _ F (fun h => hF h)]
  apply iSup_le
  intro D
  have hl := flatten_ticks 1 (k*n) D
  rw [mul_one] at hl
  rw [← hl.lintegral_comp (f := F) .of_discrete]
  apply le_trans _ (h.iterate hw hz hp D k 0)
  exact lintegral_mono fun r => value_entry (cell_zero hw)

theorem RowBound.mean (h : RowBound n w z (z*p*w) b) (hw : 0 < w) (hz : 0 ≤ z)
    (hp : 0 ≤ p) (k : ℕ) :
    z*tiltMean p (k*n:ℕ) ≤ k*(z*speed*n+b) := by
  rw [← exp_le_exp]
  exact (tiltMean_jensen _ _ hz).trans (h.tilt_exp hw hz hp k)

theorem RowBound.speed_bound (h : RowBound n w z (z*p*w) b) (hw : 0 < w)
    (hn : 0 < n) (hz : 0 ≤ z) (hp : 0 ≤ p) :
    z*n*tiltSpeed p ≤ z*speed*n+b := by
  have h₀ : Tendsto (fun k : ℕ => ((k*n:ℕ):ℝ≥0)) atTop atTop := by
    simp only [Nat.cast_mul]
    exact (tendsto_natCast_atTop_atTop (R := ℝ≥0)).atTop_mul_const (by positivity)
  apply le_of_tendsto (((tilt_limit p).comp h₀).const_mul (z*n))
  filter_upwards [eventually_gt_atTop 0] with k hk
  change z*n*(tiltMean p (k*n:ℕ) / (↑((k*n:ℕ):ℝ≥0):ℝ)) ≤ _
  rw [NNReal.coe_natCast,Nat.cast_mul (α := ℝ),← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (h.mean hw hz hp k) (Nat.cast_nonneg (α := ℝ) n)]

theorem RowBound.shape (h : RowBound n w z (z*p*w) b) (hw : 0 < w)
    (hn : 0 < n) (hz : 0 ≤ z) (hp : 0 ≤ p) {v : ℝ} (hv : |v| ≤ 1) :
    z*n*(profile v+p*v-speed) ≤ b := by
  have hs := h.speed_bound hw hn hz hp
  rw [tiltSpeed_eq] at hs
  linarith only [hs,mul_le_mul_of_nonneg_left (le_dual p hv) (show 0 ≤ z*n by positivity)]

theorem RowBound.nonnegative (h : RowBound n w z 0 b) (hw : 0 < w)
    (hn : 0 < n) (hz : 0 ≤ z) : 0 ≤ b := by
  have hh : RowBound n w z (z*0*w) b := by simpa
  simpa [profile_zero] using hh.shape hw hn hz le_rfl (by norm_num : |(0:ℝ)| ≤ 1)

end
end KPZ.PressureBlocks
