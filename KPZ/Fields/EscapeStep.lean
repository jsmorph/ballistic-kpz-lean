module

public import KPZ.Fields.Rough

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Equilibrium Intervals Real

variable {ρ : ProbabilityMeasure Profile} {t M : ℝ≥0}
  {α A c C p δ u H : ℝ}

theorem beta_scale_upper (ht : 0 < t) (hM : 1 ≤ M) :
    beta (M*t) ≤ M*beta t := by
  have hm := zero_lt_one.trans_le hM
  have hh := beta_div_antitone ht (le_mul_of_one_le_left ht.le hM)
  rw [div_le_div_iff₀ (NNReal.coe_pos.mpr (mul_pos hm ht)) (NNReal.coe_pos.mpr ht),
    NNReal.coe_mul,← mul_assoc,mul_comm (beta t)] at hh
  exact le_of_mul_le_mul_right hh (NNReal.coe_pos.mpr ht)

def slabError (C p u : ℝ) (t : ℝ≥0) := C * beta t * u^p

private theorem error_sum (ht : 0 < t) (hM : 1 ≤ M) (hC : 0 < C)
    (hu : 1 ≤ u) (p : ℝ) :
    slabError C p u t + slabError C p u (M*t) + slabError C p u ((M+1)*t) ≤
      (2*(M+1:ℝ)*C*u^p) * beta t := by
  have hu' := zero_lt_one.trans_le hu
  have h₁ := beta_scale_upper ht hM
  have h₂ := beta_scale_upper ht (show 1 ≤ M+1 by simp)
  rw [NNReal.coe_add,NNReal.coe_one] at h₂
  have hh : 0 ≤ C*u^p := by positivity
  unfold slabError
  linarith only [mul_le_mul_of_nonneg_left h₁ hh,mul_le_mul_of_nonneg_left h₂ hh]

private theorem cut_interval (t M : ℝ≥0) :
    (-(t : ℝ)) - (-(↑((M+1)*t) : ℝ)) = ↑(M*t) := by push_cast; ring

private theorem three_slabs (hπ : StationarySlopes ρ) (ht : 0 < t)
    (hM : maxSpeed ≤ M) (hc : 0 < c) (hα : α ≤ 1/2)
    (hgap : GapEstimate M A α (lowerFactor c))
    (hw : 4*A*maxSpeed*angularWidth ((M+1)*t) ≤ angularWidth t)
    (hC : 0 < C) (hp : 0 < p) (hu : 1 ≤ u)
    (hH : 4 * (1 + 2*(2*(M+1:ℝ)*C)/lowerFactor c) ≤ H) :
    ∀ᵐ ξ ∂joint hπ,
      Slab t c α (slabError C p u t) (sample (-t) 0 ξ) →
      Slab (M*t) c α (slabError C p u (M*t)) (sample (-↑((M+1)*t)) (-t) ξ) →
      Slab ((M+1)*t) c α (slabError C p u ((M+1)*t)) (sample (-↑((M+1)*t)) 0 ξ) →
      ξ ∈ escape t 0 (H*u^p) → ξ ∈ escape ((M+1)*t) 0 (H*(3/2)*u^p) := by
  have hM' : 1 ≤ M := NNReal.coe_le_coe.mp (by simpa using maxSpeed_one.trans hM)
  have hu₀ := zero_lt_one.trans_le hu
  have h₁ := sub_nonneg.mp ((cut_interval t M).ge.trans' (M*t).coe_nonneg)
  filter_upwards [maximizing_extend hπ h₁ (neg_nonpos.mpr t.coe_nonneg)]
    with ξ hξ h hm hb
  rintro ⟨y,hy,hy'⟩
  rw [sub_zero] at hy'
  obtain ⟨z,hz,hz'⟩ := hξ _ _ hy
  obtain ⟨hy₀,hy₁⟩ := maximizing_cost hy (time_zero t)
  have hz₀ := (maximizing_cost hz (cut_interval t M)).2
  have hz₁ := (maximizing_cost hz' (time_zero _)).2
  have hQ : Q0 ((M+1)*t) 0 z (sample (-↑((M+1)*t)) 0 ξ) =
      Q0 t 0 y (sample (-t) 0 ξ) + Q0 (M*t) y z (sample (-↑((M+1)*t)) (-t) ξ) :=
    by linarith only [hy₁,hz₀,hz₁]
  have hE : 0 ≤ slabError C p u t := by have := beta_pos t; unfold slabError; positivity
  have hh := h.radius_pair hm hb ht hM hc hα hE hgap hw hy₀ hQ (by positivity)
    (error_sum ht hM' hC hu p)
  refine ⟨z,hz',?_⟩
  rw [sub_zero]
  have he := mul_le_mul_of_nonneg_right hH (rpow_pos_of_pos hu₀ p).le
  have he' : 2*(2*(M+1:ℝ)*C*u^p)/lowerFactor c =
      2*(2*(M+1:ℝ)*C)/lowerFactor c * u^p := by ring
  rw [he'] at hh
  linarith only [hh,he,hy',one_le_rpow hu hp.le]

private theorem escape_step (hπ : StationarySlopes ρ) (ht : 0 < t)
    (hM : maxSpeed ≤ M) (hc : 0 < c) (hα : α ≤ 1/2)
    (hgap : GapEstimate M A α (lowerFactor c))
    (hw : 4*A*maxSpeed*angularWidth ((M+1)*t) ≤ angularWidth t)
    (hC : 0 < C) (hp : 0 < p) (hu : 1 ≤ u)
    (hH : 4 * (1 + 2*(2*(M+1:ℝ)*C)/lowerFactor c) ≤ H)
    (h : ∀ r : ℝ≥0, t ≤ r →
      (clocks r).real {ω | ¬Slab r c α (slabError C p u r) ω} ≤ C * exp (-u)) :
    (joint hπ).real (escape t 0 (H*u^p)) ≤
      3*C * exp (-u) + (joint hπ).real (escape ((M+1)*t) 0 (H*(3/2)*u^p)) := by
  have hM' : 1 ≤ M := NNReal.coe_le_coe.mp (by simpa using maxSpeed_one.trans hM)
  have h₁ := ((sample_law hπ (time_zero t)).measureReal_preimage
    (slab_measurable _ _ _ _).compl.nullMeasurableSet).le.trans (h _ le_rfl)
  have h₂ := ((sample_law hπ (cut_interval t M)).measureReal_preimage
    (slab_measurable _ _ _ _).compl.nullMeasurableSet).le.trans
    (h _ (le_mul_of_one_le_left ht.le hM'))
  have h₃ := ((sample_law hπ (time_zero ((M+1)*t))).measureReal_preimage
    (slab_measurable _ _ _ _).compl.nullMeasurableSet).le.trans
    (h _ (le_mul_of_one_le_left ht.le (by simp)))
  have h₄ := (measureReal_union_le _ _).trans (add_le_add
    ((measureReal_union_le _ _).trans (add_le_add h₁ h₂)) h₃)
  apply le_trans _ ((measureReal_union_le _ _).trans (add_le_add
    (h₄.trans_eq (show C*exp (-u)+C*exp (-u)+C*exp (-u) = 3*C*exp (-u) by ring)) le_rfl))
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [three_slabs hπ ht hM hc hα hgap hw hC hp hu hH] with ξ hh he
  by_contra hn
  exact hn (.inr (hh (by_contra fun e => hn (.inl (.inl (.inl e))))
    (by_contra fun e => hn (.inl (.inl (.inr e)))) (by_contra fun e => hn (.inl (.inr e))) he))

theorem escape_recursion (hπ : StationarySlopes ρ) (ha : AngularContraction)
    (hc : CenteredTail) (hg : BetaGrowth) (hs : SuperlinearLoss) :
    ∃ K : ℝ≥0, 1 < K ∧ ∃ H C D p η δ : ℝ,
      1 ≤ H ∧ 0 < C ∧ 0 < D ∧ 0 < p ∧ 0 < η ∧ 0 < δ ∧
      ∀ᶠ t : ℝ≥0 in atTop, ∀ u : ℝ, 1 ≤ u → u ≤ (t : ℝ)^δ →
        (joint hπ).real (escape t 0 (H*u^p)) ≤
          3*C * exp (-u) + (joint hπ).real (escape (K*t) 0 (H*(3/2)*u^p)) ∧
        (joint hπ).real (escape t 0 (H*u^p)) ≤ C * exp (-u) + D/(H*u^p)^η := by
  obtain ⟨c,hc₀,hslab⟩ := slab_bounds ha hc hg
  obtain ⟨M,hM,A,α,hα,hα',hgap,hw⟩ := large_cut ha hs hc₀
  obtain ⟨C,p,δ,hC,hp,hδ,h⟩ := hslab α hα hα'
  obtain ⟨J,D,η,_,hD,hη,hr⟩ := rough_escape hπ
    (local_of_growth ha hc hg (by norm_num)) hs hc₀
  let H := max 1 (max (J*C) (4*(1+2*(2*(M+1:ℝ)*C)/lowerFactor c)))
  have hH : 1 ≤ H := le_max_left _ _
  have hH₁ : J*C ≤ H := (le_max_left _ _).trans (le_max_right _ _)
  have hH₂ : 4*(1+2*(2*(M+1:ℝ)*C)/lowerFactor c) ≤ H :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hm := NNReal.coe_pos.mp (maxSpeed_pos.trans_le hM)
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  refine ⟨M+1,lt_add_of_pos_left _ hm,H,C,D,p,η,δ,hH,hC,hD,hp,hη,hδ,?_⟩
  filter_upwards [hw,eventually_ge_atTop T,eventually_ge_atTop 1] with t hw ht ht' u hu hu'
  constructor
  · exact escape_step hπ (zero_lt_one.trans_le ht') hM hc₀ hα' hgap hw hC hp hu hH₂
      (fun r htr => hT _ (ht.trans htr) _ hu (hu'.trans
        (rpow_le_rpow t.coe_nonneg (NNReal.coe_le_coe.mpr htr) hδ.le)))
  · have hb := beta_pos t
    have hu₀ := zero_lt_one.trans_le hu
    apply le_trans _ (add_le_add (hT t ht u hu hu') le_rfl)
    exact hr _ ht' _ _ _ hα' (by positivity)
      (one_le_mul_of_one_le_of_one_le hH (one_le_rpow hu hp.le))
      (by linarith only [mul_le_mul_of_nonneg_right hH₁ (show 0 ≤ beta t*u^p by positivity)])

end
end KPZ.Fields
