module

public import KPZ.Response.TimedMass

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Marks

namespace Experiment

open Fields Calibration Truncation Motion
open scoped ENNReal

variable {n N : ℝ≥0} {ε a C L : ℝ} {m : ℕ} {e : Experiment}

def early (n : ℝ≥0) (ε : ℝ) : Set ℝ := Set.Ioc 0 ((n:ℝ)^(1-ε))

theorem early_subset (hn : 1 ≤ (n:ℝ)) (hε : 0 < ε) (hN : n ≤ N) :
    early n ε ⊆ Set.Ioc (0:ℝ) N := by
  apply Set.Ioc_subset_Ioc_right
  exact le_trans (by simpa using rpow_le_rpow_of_exponent_le hn (show 1-ε ≤ 1 by linarith))
    (NNReal.coe_le_coe.mpr hN)

private theorem clipped_small (hn : 1 ≤ (n:ℝ)) (hN : (N:ℝ) ≤ (n:ℝ)^2)
    (hC : 0 < C) (hL : L ≤ n) (hL' : 1 ≤ L)
    (hd : 6*C*(n:ℝ)^15*exp (-scale n/2) ≤ ((n:ℝ)^m)⁻¹) :
    6*L^2 * (C*(n:ℝ)^10*exp (-scale n)) * N ≤ ((n:ℝ)^m)⁻¹ := by
  have hh : exp (-scale n) ≤ exp (-scale n/2) :=
    exp_le_exp.mpr (by linarith only [show 0 ≤ scale n from sq_nonneg _])
  calc
    _ ≤ 6*(n:ℝ)^2 * (C*(n:ℝ)^10*exp (-scale n/2)) * (n:ℝ)^2 := by gcongr
    _ = 6*C*(n:ℝ)^14*exp (-scale n/2) := by ring
    _ ≤ _ := by apply le_trans _ hd; gcongr; norm_num

theorem early_clipped (hn : 1 ≤ (n:ℝ)) (hε : 0 < ε) (hN : n ≤ N)
    (hN' : (N:ℝ) ≤ (n:ℝ)^2) (hC : 0 < C) (hL : L ≤ n) (hL' : 1 ≤ L)
    (he : e.Separated) (hd : 6*C*(n:ℝ)^15*exp (-scale n/2) ≤ ((n:ℝ)^m)⁻¹)
    (h : ∀ t : ℝ≥0, 0 < t → (t:ℝ) ≤ (n:ℝ)^(1-ε) →
      (cutsLaw N t).real e.active ≤ C*(n:ℝ)^10*exp (-scale n)) :
    timeMass N (early n ε) (e.clipped n L) ≤ ENNReal.ofReal (((n:ℝ)^m)⁻¹) := by
  refine (timeMass_bound (early_subset hn hε hN) measurableSet_Ioc ?_).trans
    (ENNReal.ofReal_le_ofReal (clipped_small hn hN' hC hL hL' hd))
  intro s hs
  have hm := h s.toNNReal (Real.toNNReal_pos.mpr hs.1)
    (by rw [Real.coe_toNNReal _ hs.1.le]; exact hs.2)
  rw [Real.coe_toNNReal _ hs.1.le] at hm
  exact (clipped_at_cut he hL' n N s).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hm (by positivity)))

private theorem twice_inverse (hn : 2 ≤ (n:ℝ)) (m : ℕ) :
    ENNReal.ofReal (((n:ℝ)^(m+1))⁻¹) + ENNReal.ofReal (((n:ℝ)^(m+1))⁻¹) ≤
      ENNReal.ofReal (((n:ℝ)^m)⁻¹) := by
  have hn₀ : 0 < (n:ℝ) := by linarith
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),← two_mul,pow_succ]
  apply ENNReal.ofReal_le_ofReal
  field_simp
  exact hn

/-- The early-time estimate (enc-early) in expectation, for all horizons
from n through n² and arbitrary deterministic rewards. -/
theorem early_mass (ha : AngularContraction) (hc : Fields.CenteredTail)
    (hg : BetaGrowth) (hs : SuperlinearLoss) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ a : ℝ, 0 < a ∧ ∀ m : ℕ, ∀ᶠ n : ℝ≥0 in atTop,
      ∀ N : ℝ≥0, n ≤ N → (N:ℝ) ≤ (n:ℝ)^2 → ∀ e : Experiment,
      e.Admissible ⌊(n:ℝ)^2⌋₊ ((n:ℝ)^(-a)*spatialWidth n) →
        timeMass N (early n ε) e.combined ≤ ENNReal.ofReal (((n:ℝ)^m)⁻¹) := by
  obtain ⟨a,C,ha',hC,h⟩ := early_active ha hc hg hs hε hε'
  obtain ⟨b,hb,hi⟩ := integrated ha hc hg hs
  have ht := NNReal.tendsto_coe_atTop.mpr tendsto_id
  refine ⟨a,ha',fun m => ?_⟩
  filter_upwards [h,hi (m+1),decay (6*C) (m+1),ht.eventually_ge_atTop 2,
    (tendsto_log_atTop.comp ht).eventually_ge_atTop 1,log_absorb b zero_lt_one zero_lt_one]
    with n h hi hd hn hl hL N hN hN' e he
  change 2 ≤ (n:ℝ) at hn
  have hn₁ : 1 ≤ (n:ℝ) := by linarith
  have hn₀ := zero_lt_one.trans_le hn₁
  have hw := spatialWidth_pos (NNReal.coe_pos.mp hn₀)
  have hg : 0 < (n:ℝ)^(-a)*spatialWidth n := by positivity
  rw [rpow_one,one_mul] at hL
  have hc := early_clipped hn₁ hε hN hN' hC hL (one_le_rpow hl hb.le)
    (he.separated hg) hd (fun t ht ht' => h N hN hN' t ht ht' e he)
  exact (e.timeMass_combined (early_subset hn₁ hε hN) n _).trans ((add_le_add hc
    (hi _ le_rfl N hN' e _ he)).trans (twice_inverse hn m))

end Experiment

end Response

end
end KPZ
