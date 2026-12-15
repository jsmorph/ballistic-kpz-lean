module

public import KPZ.Response.AnnulusLeftover

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Annulus

open Calibration Fields Comparison.Endpoint Comparison.Shape Comparison.Motion

theorem two_scale (g : Ratio) (m : ℕ) :
    Schedule g (fun k => (g.K:ℝ≥0)^(m+k)) := by
  have hK : (1:ℝ≥0) ≤ g.K := NNReal.coe_le_coe.mp (by
    rw [NNReal.coe_one,NNReal.coe_natCast]
    linarith [g.size])
  refine ⟨one_le_pow₀ hK,fun k => ?_,fun k => ⟨(g.K:ℤ)^(m+k),by simp⟩⟩
  rw [← Nat.add_assoc,pow_succ',mul_comm]

theorem failure_bound {n : ℝ≥0} {η : ℝ} {m : ℕ}
    (hn : 2 ≤ (n:ℝ)) (hh : 65*log (n:ℝ) ≤ η*m) :
    2*exp (-η*m) ≤ failure n := by
  have hn₀ : 0 < (n:ℝ) := by linarith
  have h : exp (-η*m) ≤ ((n:ℝ)^65)⁻¹ := by
    rw [← exp_log (by positivity : 0 < (n:ℝ)^65), ← exp_neg, exp_le_exp,log_pow]
    push_cast
    linarith only [hh]
  refine (mul_le_mul hn h (exp_pos _).le hn₀.le).trans_eq ?_
  unfold failure small
  field_simp

theorem lengths (g : Ratio) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ η : ℝ, 0 < ρ ∧ 0 < η ∧ ∀ᶠ n : ℝ≥0 in atTop, ∃ (m : ℕ) (r : ℕ → ℝ≥0),
      0 < m ∧ Schedule g r ∧ (n:ℝ)^ρ ≤ 2^m ∧ (2:ℝ)^m ≤ r 0 ∧
      (r (3*m+1):ℝ) ≤ (n:ℝ)^δ ∧ 2*exp (-η*m) ≤ failure n := by
  have hK : 1 < (g.K:ℝ) := by linarith [g.size]
  have hlog := log_pos hK
  have h₂ := log_pos (by norm_num : (1:ℝ) < 2)
  let κ := δ/(5*log g.K)
  have hκ : 0 < κ := by unfold κ; positivity
  let ρ := κ*log 2/2
  have ht := NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hi := (tendsto_log_atTop.comp ht).const_mul_atTop hκ
  refine ⟨ρ,130/κ,by unfold ρ; positivity,by positivity,?_⟩
  filter_upwards [ht.eventually_ge_atTop 2,hi.eventually_ge_atTop 2] with n hn h
  change 2 ≤ (n:ℝ) at hn
  change 2 ≤ κ*log (n:ℝ) at h
  have hn₀ : 0 < (n:ℝ) := by linarith
  let m := ⌊κ*log (n:ℝ)⌋₊
  have hlo : κ*log (n:ℝ) ≤ 2*m := by
    have hh : κ*log (n:ℝ) < (m:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have hhi : (m:ℝ) ≤ κ*log (n:ℝ) := Nat.floor_le (by linarith)
  have hm : 0 < m := Nat.cast_pos.mp (show (0:ℝ) < m by linarith)
  refine ⟨m,_,hm,two_scale g m,?_,?_,?_,failure_bound hn ?_⟩
  · rw [← log_le_log_iff (by positivity) (by positivity),log_rpow hn₀,log_pow]
    unfold ρ
    linarith only [mul_le_mul_of_nonneg_right hlo h₂.le]
  · simp only [Nat.add_zero,NNReal.coe_pow,NNReal.coe_natCast]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [g.size]) _
  · simp only [NNReal.coe_pow,NNReal.coe_natCast]
    have hK₀ := zero_lt_one.trans hK
    rw [← log_le_log_iff (by positivity) (by positivity),log_rpow hn₀,log_pow]
    push_cast
    calc
      _ ≤ (5*(κ*log (n:ℝ)))*log g.K := by gcongr; linarith
      _ = _ := by unfold κ; field_simp
  · field_simp
    linarith only [hlo]

end Annulus

end Coordinates

end Response

end
end KPZ
