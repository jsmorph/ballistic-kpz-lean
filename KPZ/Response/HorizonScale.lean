module

public import KPZ.Response.HorizonPad

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

open KPZ.Response.Trials

namespace Shell

open Calibration Fields Comparison.Endpoint Comparison.Shape Annulus Geometry
open Band

open Coarse

theorem dyad_tendsto : Tendsto dyad atTop atTop := by
  apply NNReal.tendsto_coe_atTop.mp
  simpa only [dyad_real] using
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))

theorem powers (C p : ℝ) : ∀ᶠ t : ℕ in atTop, C*(t:ℝ)^p ≤ (2:ℝ)^t := by
  have ht := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p (log 2)
    (log_pos (by norm_num))).comp tendsto_natCast_atTop_atTop).const_mul C
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with t ht
  simp only [Function.comp_apply,neg_mul,mul_comm (log 2),exp_neg,exp_nat_mul,
    exp_log (by norm_num : (0:ℝ) < 2),← div_eq_mul_inv,← mul_div_assoc] at ht
  exact (div_lt_one (by positivity : (0:ℝ) < 2^t)).mp ht |>.le

theorem dyad_factor {l k : ℕ} {G : ℝ} (hl : l ≤ k) (he : (dyad k:ℝ) = G*dyad l) :
    beta (dyad k) ≤ G*beta (dyad l) ∧ spatialWidth (dyad k) ≤ G*spatialWidth (dyad l) := by
  have hp := NNReal.coe_pos.mpr (dyad_pos l)
  have hq := NNReal.coe_pos.mpr (dyad_pos k)
  have hb := (div_le_div_iff₀ hq (beta_pos _)).mp (beta_ratio (dyad_pos _) (dyad_mono hl))
  have hw := (div_le_div_iff₀ hq (spatialWidth_pos (dyad_pos _))).mp
    (spatialWidth_ratio (dyad_pos _) (dyad_mono hl)).1
  rw [he] at hb hw
  constructor <;> apply le_of_mul_le_mul_right _ hp <;> linarith only [hb,hw]

namespace Descent

variable (g : Descent) (l j : ℕ)

def index := l+4+g.m*j
abbrev stage := dyad (g.index l j)

theorem index_ge : l ≤ g.index l j := by unfold index; omega
theorem index_mono (l : ℕ) : Monotone (g.index l) := by intro i j h; unfold index; gcongr
theorem stage_mono (l : ℕ) : Monotone (g.stage l) := dyad_mono.comp (g.index_mono l)
theorem stage_pos : 0 < (g.stage l j:ℝ) := NNReal.coe_pos.mpr (dyad_pos _)
theorem stage_ge : 1 ≤ (g.stage l j:ℝ) := by exact_mod_cast dyad_ge (g.index l j)

theorem stage_zero : (g.stage l 0:ℝ) = 16*dyad l := by
  simp only [stage,index,dyad_real,mul_zero,add_zero,pow_add]
  ring

theorem stage_succ_nnreal : g.stage l (j+1) = g.K*g.stage l j := by
  simp only [stage,index,dyad,g.power,Nat.cast_pow,Nat.cast_ofNat,Nat.mul_succ,pow_add]
  ring

theorem stage_succ : (g.stage l (j+1):ℝ) = g.K*g.stage l j := by
  rw [stage_succ_nnreal,NNReal.coe_mul,NNReal.coe_natCast]

theorem stage_three : (g.stage l (j+3):ℝ) = (g.K:ℝ)^3*g.stage l j := by
  rw [stage_succ,stage_succ,stage_succ]
  ring

theorem stage_factor : beta (g.stage l (j+1)) ≤ g.K*beta (g.stage l j) ∧
    spatialWidth (g.stage l (j+1)) ≤ g.K*spatialWidth (g.stage l j) :=
  dyad_factor (g.index_mono l (Nat.le_succ j)) (g.stage_succ l j)

theorem top {N : ℝ≥0} (hN : 32*(dyad l:ℝ) ≤ N) :
    ∃ j, 2*(g.stage l j:ℝ) ≤ N ∧ (N:ℝ) < 2*(g.stage l (j+1):ℝ) := by
  have hp : ∃ j, (N:ℝ) < 2*(g.stage l j:ℝ) := by
    obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (N:ℝ) g.one
    have h : (g.stage l j:ℝ) = (g.K:ℝ)^j * g.stage l 0 := by
      clear hj
      induction j with
      | zero => simp
      | succ j ih => rw [g.stage_succ,ih,pow_succ',mul_assoc]
    refine ⟨j,?_⟩
    rw [h]
    linarith only [hj,N.coe_nonneg,mul_le_mul_of_nonneg_left (g.stage_ge l 0)
      (by positivity : 0 ≤ (g.K:ℝ)^j)]
  have ht := Nat.find_spec hp
  cases he : Nat.find hp with
  | zero => rw [he,g.stage_zero] at ht; linarith only [ht,hN]
  | succ j =>
    have hj : j < Nat.find hp := by rw [he]; omega
    exact ⟨j,le_of_not_gt (Nat.find_min hp hj),by rwa [he] at ht⟩

end Descent

end Shell

end Coordinates

end Response

end
end KPZ
