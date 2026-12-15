module

public import KPZ.Response.Tube

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals Calibration Fields

namespace Diameter

open Motion Marks

variable {t N : ℝ≥0} {c R C D u : ℝ}

def Controlled (t N : ℝ≥0) (D : ℝ) (ξ : Timeline) :=
  (∀ x, Eligible t N (beta t) x ξ → |(x:ℝ)| ≤ D*spatialWidth t) ∧ Tube 0 t N 0 D ξ

theorem control_union (ht : 0 < t) (hN : t ≤ N) (hc : 0 < c)
    (hR : R*maxSpeed ≤ D) (hC : C ≤ D) (hD : C+u ≤ c/2*D) :
    process.real {ξ | ¬Controlled t N D ξ} ≤
      process.real {ξ | ¬NearCut t N (beta t) R ξ} +
      (clocks t).real {ω | ¬Window t (R*maxSpeed*spatialWidth t) (C*beta t) ω} +
      (clocks t).real {ω | ¬PathCosts t c u ω} := by
  have h := cut_law (show (t:ℝ)-0 = t by ring)
  rw [← h.measureReal_preimage (s := {ω | ¬Window t (R*maxSpeed*spatialWidth t)
    (C*beta t) ω}) (window_measurable _ _ _).compl.nullMeasurableSet,
    ← h.measureReal_preimage (s := {ω | ¬PathCosts t c u ω})
      (pathCosts_measurable _ _ _).compl.nullMeasurableSet]
  apply le_trans _ (add_le_add_left (measureReal_union_le _ _) _)
  apply le_trans _ (measureReal_union_le _ _)
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [concat t.coe_nonneg (NNReal.coe_le_coe.mpr hN),cut_consistent 0 t,
    cut_consistent t N,cut_depth 0 N] with ξ hj h₁ h₂ hd
  intro hbad
  by_contra hgood
  simp only [Set.mem_union,Set.mem_preimage,Set.mem_ofPred_eq,not_or,not_not] at hgood
  have hl : Legal (ξ (0,t),ξ (t,N)) := ⟨h₁,h₂,by rwa [← hj]⟩
  apply hbad
  refine ⟨?_,tube_origin ht hc hC hD hj hl hgood.1.1 hgood.1.2 hgood.2⟩
  rintro x ⟨k,hk,hs⟩
  have hh := hgood.1.1 _ _ hk hs
  rw [← radius_mul ht x,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right hh maxSpeed_pos.le).trans hR) (spatialWidth_pos ht).le

theorem exp_neg_le (hu : 0 < u) (m : ℕ) :
    exp (-u) ≤ (m.factorial:ℝ) / u^m := by
  rw [exp_neg,inv_eq_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
  exact (div_le_iff₀ (by positivity)).mp (pow_div_factorial_le_exp _ hu.le _)

theorem merge_error (hN : 1 ≤ N) (hu : 1 ≤ u) {a b d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (m : ℕ) :
    a*N*exp (-u) + b*exp (-u) + d/u^m ≤
      ((a+b)*m.factorial+d)*N/u^m := by
  have hN' : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hp := zero_lt_one.trans_le hu
  have h := exp_neg_le hp m
  apply (add_le_add_left (add_le_add (mul_le_mul_of_nonneg_left h (by positivity))
    (mul_le_mul_of_nonneg_left h hb.le)) _).trans
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,← add_div,div_le_div_iff_of_pos_right
    (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hN' (by positivity : 0 ≤ b*(m.factorial:ℝ)+d)]

def ControlTail (H q δ : ℝ) :=
  ∀ m : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ u : ℝ, 1 ≤ u → u ≤ (t:ℝ)^δ →
    ∀ N : ℝ≥0, t ≤ N → process.real {ξ | ¬Controlled t N (H*u^q) ξ} ≤ C*N/u^m

theorem control_tails (ha : AngularContraction) (hg : BetaGrowth) (hc : Fields.CenteredTail)
    (hs : SuperlinearLoss) :
    ∃ H q δ : ℝ, 1 ≤ H ∧ 1 ≤ q ∧ 0 < δ ∧ ControlTail H q δ := by
  obtain ⟨R,A,r,δ₁,hR,hA,hr,hδ₁,h₁⟩ := near_free_motion ha hc hg hs
  have hR' := one_le_mul_of_one_le_of_one_le hR maxSpeed_one
  obtain ⟨B,b,δ₂,hB,hb,hδ₂,h₂⟩ := window_bounds ha hc hg hR' hr.le
  obtain ⟨c,hc₀,hc₁,h₃⟩ := path_cost_tails
    (local_of_growth ha hc hg (by norm_num : (0.99:ℝ) < 1)).estimates_of_fixed hg
  let H := R*maxSpeed + 2*(B+1)/c
  let q := max (max r b) 1
  have hH₁ : R*maxSpeed ≤ H := le_add_of_nonneg_right (by positivity)
  have hH₂ : 2*(B+1)/c ≤ H := le_add_of_nonneg_left (zero_le_one.trans hR')
  have hH₃ : B+1 ≤ c/2*H := by
    rw [div_le_iff₀ hc₀] at hH₂
    linarith only [hH₂]
  have hH : B ≤ H := by
    apply le_trans _ hH₂
    rw [le_div_iff₀ hc₀]
    linarith only [mul_le_of_le_one_right hB.le hc₁,hB]
  have hq : 1 ≤ q := le_max_right _ _
  refine ⟨H,q,min δ₁ δ₂,hR'.trans hH₁,hq,lt_min hδ₁ hδ₂,?_⟩
  intro m
  obtain ⟨L,hL,hl⟩ := h₃ m
  refine ⟨(A+B)*m.factorial+L,by positivity,?_⟩
  filter_upwards [h₁,h₂,hl,eventually_ge_atTop 1] with t h₁ h₂ h₃ ht u hu hu' N hN
  have ht₀ : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have h₄ := h₁ u hu (hu'.trans (rpow_le_rpow_of_exponent_le ht₀ (min_le_left _ _))) N hN
  have h₅ := h₂ u hu (hu'.trans (rpow_le_rpow_of_exponent_le ht₀ (min_le_right _ _)))
  have hu₀ := zero_lt_one.trans_le hu
  have hR'' : R*u^r*maxSpeed ≤ H*u^q := by
    rw [mul_right_comm]
    exact mul_le_mul hH₁ (rpow_le_rpow_of_exponent_le hu
      ((le_max_left _ _).trans (le_max_left _ _))) (by positivity)
        (zero_le_one.trans (hR'.trans hH₁))
  have hB' := rpow_le_rpow_of_exponent_le hu
    (show b ≤ q from (le_max_right _ _).trans (le_max_left _ _))
  have hC : B*u^b ≤ H*u^q :=
    mul_le_mul hH hB' (by positivity) (hB.trans_le hH).le
  have hD : B*u^b + u ≤ c/2*(H*u^q) := by
    have h₆ : u ≤ u^q := (rpow_one u).symm.trans_le (rpow_le_rpow_of_exponent_le hu hq)
    linarith only [h₆,mul_le_mul_of_nonneg_left hB' hB.le,
      mul_le_mul_of_nonneg_right hH₃ (by positivity : 0 ≤ u^q)]
  rw [mul_right_comm R maxSpeed,mul_right_comm B (beta t)] at h₅
  exact (control_union (zero_lt_one.trans_le ht) hN hc₀ hR'' hC hD).trans
    ((add_le_add (add_le_add h₄ h₅) (h₃ u hu)).trans
      (merge_error (ht.trans hN) hu hA hB hL m))

end Diameter

end Response

end
end KPZ
