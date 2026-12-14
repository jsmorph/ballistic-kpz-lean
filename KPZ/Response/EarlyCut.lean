module

public import KPZ.Response.CutContact

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals Calibration Fields

/-- A cut between n and Kn for reducing the common terminal event to
meeting of paths near the optimum from a single starting site. -/
theorem early_cut (ha : AngularContraction) (hc : Fields.CenteredTail) (hg : BetaGrowth)
    (hs : SuperlinearLoss) :
    ∃ K : ℝ≥0, 1 ≤ K ∧ ∃ C p δ : ℝ, 0 < C ∧ 0 < p ∧ 0 < δ ∧
      ∀ᶠ n : ℝ≥0 in atTop, ∀ u : ℝ, 1 ≤ u → u ≤ (n:ℝ)^δ →
        ∀ N : ℝ≥0, n ≤ N → ∃ t : ℝ≥0, n ≤ t ∧ t ≤ K*n ∧
          ∀ A : ℝ, C*beta n*u^p ≤ A →
            (clocks N).real {ω | ¬CommonEnd ⌊u*spatialWidth n⌋₊ ω} ≤
              process.real {ξ | ¬NearMeeting t N A ξ} + C*N*exp (-u) := by
  obtain ⟨K,hK,H,L,q,η,hH,hL,hq,hη,hf⟩ := free_motion ha hc hg hs
  have hK' : 1 ≤ K := le_trans (by norm_num) hK
  have hK₁ : (1:ℝ) ≤ K := by exact_mod_cast hK'
  have hK₀ := zero_lt_one.trans_le hK₁
  have hH₀ := zero_lt_one.trans_le hH
  have hv := maxSpeed_pos
  let D := 1 + H*maxSpeed
  have hd : 1 ≤ D := le_add_of_nonneg_right (by positivity)
  obtain ⟨B,p,δ,hB,hp,hδ,hw⟩ := window_bounds ha hc hg hd (zero_le_one.trans (le_max_right q 1))
  obtain ⟨T,hT⟩ := eventually_atTop.mp hf
  obtain ⟨S,hS⟩ := eventually_atTop.mp hw
  let C := 4*B*K + B + 12*L
  have hC : 0 < C := by unfold C; positivity
  refine ⟨K,hK',C,p,min η δ,hC,hp,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop T,eventually_ge_atTop S]
    with n hn ht hs' u hu hu' N hN
  have hn₀ := zero_lt_one.trans_le hn
  have hu₀ := zero_lt_one.trans_le hu
  obtain ⟨k,t,hnt,hkt,he,hk⟩ := geometric_cover hn hN hK
  refine ⟨t,hnt,hkt,?_⟩
  intro A hA
  have ht₀ := hn₀.trans_le hnt
  have hnt' : (n:ℝ) ≤ t := by exact_mod_cast hnt
  have htp : (1:ℝ) ≤ t := by exact_mod_cast hn.trans hnt
  have hnp : (1:ℝ) ≤ N := by exact_mod_cast hn.trans hN
  have hu₁ := hu'.trans (rpow_le_rpow n.coe_nonneg hnt' (le_min hη.le hδ.le))
  have h₁ := hT t (ht.trans hnt) u hu (hu₁.trans
    (rpow_le_rpow_of_exponent_le htp (min_le_left _ _))) k
  rw [he] at h₁
  have h₂ := hS t (hs'.trans hnt) u hu (hu₁.trans
    (rpow_le_rpow_of_exponent_le htp (min_le_right _ _)))
  have h₃ : t ≤ N := by
    rw [← he]
    exact le_mul_of_one_le_left ht₀.le (one_le_pow₀ hK')
  have hR : (⌊u*spatialWidth n⌋₊:ℝ) + H*u^q*(maxSpeed*spatialWidth t) ≤
      D*u^(max q 1)*spatialWidth t := by
    have h₄ : u ≤ u^(max q 1) := by
      simpa using rpow_le_rpow_of_exponent_le hu (le_max_right q 1)
    have h₅ := spatialWidth_pos hn₀
    apply le_trans (add_le_add
      ((Nat.floor_le (by positivity : 0 ≤ u*spatialWidth n)).trans
        (mul_le_mul h₄ (spatialWidth_mono hn₀ hnt) h₅.le (by positivity)))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_exponent_le hu (le_max_left q 1)) hH₀.le)
        (mul_pos hv (spatialWidth_pos ht₀)).le))
    unfold D
    exact le_of_eq (by ring)
  have hE : 4*(B*beta t*u^p) ≤ A :=
    calc
      _ ≤ 4*(B*(K*beta n)*u^p) := by
        have hb := (beta_mono ht₀ hkt).trans (beta_scale_upper hn₀ hK')
        gcongr
      _ = 4*B*K*beta n*u^p := by ring
      _ ≤ A := (larger_error n (by positivity) (show 4*B*K ≤ C by unfold C; linarith) le_rfl hu).trans hA
  apply (common_end_bound ht₀ h₃ (by positivity) hR hE).trans
  rw [add_assoc]
  apply add_le_add le_rfl
  apply (add_le_add h₂ (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 3))).trans
  have h₄ : 3*(k:ℝ)+1 ≤ 4*N := by linarith
  unfold C
  linarith only [mul_le_mul_of_nonneg_right h₄ (show 0 ≤ L*exp (-u) by positivity),
    mul_le_mul_of_nonneg_right hnp (show 0 ≤ B*exp (-u) by positivity),
    (show 0 ≤ B*K*N*exp (-u) by positivity)]

end Response

end
end KPZ
