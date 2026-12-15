module

public import KPZ.EndpointMoments.Envelope
public import KPZ.Fields.Relative
public import KPZ.Centered.Theorem
public import KPZ.PressureBlocks.ReturnNorm

@[expose] public section

namespace KPZ.EndpointMoments

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open Calibration Fields Real
noncomputable section

variable {α a : ℝ} {t : ℝ≥0} {x : ℤ} {n : ℕ}

open PressureBlocks Barrier

private theorem threshold {K : ℝ} (hK : 0 < K) :
    ∀ᶠ t : ℝ≥0 in atTop, ∀ (x : ℤ) (a : ℝ), Window t x a →
      |((x:ℝ)-↑(0:ℤ))/t| ≤ 1/2 ∧ shapeCost t 0 x < (t:ℝ)^(3/4:ℝ) ∧ K*a ≤ speed*t := by
  have h : Tendsto (fun t : ℝ≥0 => (t:ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have h₁ := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp h
  have h₂ := (tendsto_sqrt_atTop.comp h)
  filter_upwards [h.eventually (eventually_gt_atTop 0),h₁.eventually (eventually_gt_atTop speed),
    h₂.eventually (eventually_ge_atTop K)] with t ht hu hv x a ha
  refine ⟨?_,ha.shape.trans_lt (ha.upper.trans_lt ?_),
    (mul_le_mul_of_nonneg_left ha.upper hK.le).trans ?_⟩
  · rw [Int.cast_zero,sub_zero,abs_div,abs_of_pos ht,div_le_iff₀ ht]
    linarith only [ha.distance]
  · rw [sqrt_eq_rpow,show (3/4:ℝ) = 1/4+1/2 by norm_num,rpow_add ht]
    exact mul_lt_mul_of_pos_right hu (rpow_pos_of_pos ht _)
  exact (mul_le_mul_of_nonneg_right hv (mul_nonneg speed_pos.le (sqrt_nonneg _))).trans_eq
    (by simp only [Function.comp_apply]; rw [mul_left_comm,← sq,sq_sqrt ht.le])

private theorem offer_chance :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ (x : ℤ) (a : ℝ), Window t x a →
      1/2 ≤ (clocks t).real (offers t {0} {x} (K*a)) := by
  have hm := near_mean angular_contraction Centered.tail beta_growth
  obtain ⟨C,p,δ,hC,hp,hδ,he⟩ :=
    Centered.tail.point angular_contraction Centered.window_tail hm
  have hv := tendsto_exp_neg_atTop_nhds_zero.const_mul C
  rw [mul_zero] at hv
  obtain ⟨u,hu,hu'⟩ := ((eventually_ge_atTop 1).and
    (hv.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))).exists
  let K := 2+C*u^p
  have hk : 1 ≤ K := by
    have hu₀ := zero_lt_one.trans_le hu
    unfold K
    exact le_add_of_le_of_nonneg (by norm_num) (by positivity)
  have ht := (tendsto_rpow_atTop hδ).comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  refine ⟨K,hk,?_⟩
  filter_upwards [he,threshold (zero_lt_one.trans_le hk),ht.eventually (eventually_ge_atTop u)]
    with t h hs ht x a ha
  obtain ⟨hd,hc,hk'⟩ := hs x a ha
  rw [offers_singleton]
  suffices (clocks t).real (offer t 0 x (K*a))ᶜ ≤ 1/2 by
    rw [probReal_compl_eq_one_sub (offer_measurable _ _ _ _)] at this
    linarith
  refine le_trans ?_ ((h u hu ht x).trans hu'.le)
  apply real_mono_ae
  filter_upwards [finite_depth t] with ω hω
  intro h₁ h₂
  apply h₁
  apply offer_of_Q0 (hω _) hk'
  have h₃ := (abs_le.mp (h₂ hd hc)).2
  have hu₀ := zero_lt_one.trans_le hu
  unfold K
  linarith only [h₃,ha.pos,ha.shape,
    mul_le_mul_of_nonneg_right ha.beta (by positivity : 0 ≤ C*u^p)]

theorem passage :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ (x : ℤ) (a : ℝ), Window n x a →
      (grid 1 n).real {ω | ¬Passage ω {0} {x} (K*a)} ≤ 3/4 := by
  obtain ⟨D,hD,hd⟩ := offer_chance
  obtain ⟨A⟩ := Centered.regime_exists
  obtain ⟨R,hR,h⟩ := A.A.high_savings (by decide : 0 < 2) (by norm_num : (0:ℝ) < 1/8)
  obtain ⟨I,hI⟩ := eventually_atTop.mp (h.and A.envelope)
  have hK := zero_lt_one.trans_le A.hK
  refine ⟨D+2*R*A.K,le_add_of_le_of_nonneg hD (by positivity),?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ≥0)).eventually
    (hd.and (Centered.dyadic_time I))] with n hn x a ha
  obtain ⟨hd,i,hi,h₁,h₂⟩ := hn
  rw [NNReal.coe_natCast] at h₁ h₂
  have hn' : n ≤ 2 * Dyad.duration i := by
    rw [← Nat.cast_le (α := ℝ)]
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Dyad.cast_duration] using h₂
  obtain ⟨he,hb⟩ := hI i hi
  have hs := (beta_mono (by positivity : 0 < (2:ℝ≥0)^i)
    (show (2:ℝ≥0)^i ≤ n by exact_mod_cast h₁)).trans ha.beta
  have hu := hb.trans (mul_le_mul_of_nonneg_left hs hK.le)
  have hv := he n hn' {0} Set.univ (Or.inl (short_singleton (Dyad.radius_pos _ _).le _))
  have hw := he n hn' Set.univ {x} (Or.inr (short_singleton (Dyad.radius_pos _ _).le _))
  have h₃ := (hd x a ha).trans (passage_chance n {0} {x} _ (R*Contact.amplitude A.α i))
  have h₄ : D*a + 2*(R*Contact.amplitude A.α i) ≤ (D+2*R*A.K)*a := by
    linarith only [mul_le_mul_of_nonneg_left hu hR.le]
  change (grid 1 n).real {ω | Passage ω {0} {x} _}ᶜ ≤ _
  rw [probReal_compl_eq_one_sub (passage_measurable _ _ _)]
  have h₅ := measureReal_mono (μ := grid 1 n)
    (show {ω | Passage ω {0} {x} (D*a + 2*(R*Contact.amplitude A.α i))} ⊆
      {ω | Passage ω {0} {x} ((D+2*R*A.K)*a)} from fun _ hp => hp.mono h₄)
    (measure_ne_top _ _)
  linarith only [hv,hw,h₃,h₅]

end

end KPZ.EndpointMoments
