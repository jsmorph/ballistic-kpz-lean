module

public import KPZ.Response.FreeMotion
public import KPZ.Fields.WideWindow

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Fields Intervals Calibration

variable {t N n K : ℝ≥0} {R A B E : ℝ}

theorem free_replacement (ht : 0 < t) (hN : t ≤ N) (x : ℤ)
    (hx : |(x:ℝ)| ≤ A) (hr : R * (maxSpeed * spatialWidth t) ≤ A) :
    ∀ᵐ ξ ∂process, FreeCut t N R ξ → Window t A E (ξ (0,t)) →
      (seed 0 (ξ (0,N)) : ℝ) - seed x (ξ (0,N)) ≤ 2 * E := by
  filter_upwards [cut_depth 0 N,cut_depth t N,seed_extend t.coe_nonneg (NNReal.coe_le_coe.mpr hN)]
    with ξ h₀ hd h hcut hw
  obtain ⟨w,hw'⟩ := freeEnd_exists (h₀ 0)
  obtain ⟨y,k,r,hy,hk,hr',he'⟩ := hcut w hw'
  have he := he'.trans (Nat.add_le_add_left ((passageScore_eq.mp hr').le_seed (hd y)) k)
  have hy' : |(y:ℝ)| ≤ A := by
    rw [← radius_mul ht]
    exact (mul_le_mul_of_nonneg_right hy (mul_pos maxSpeed_pos (spatialWidth_pos ht)).le).trans hr
  obtain ⟨hl,h₁⟩ := hw x y hx hy'
  obtain ⟨l,hl⟩ := WithBot.ne_bot_iff_exists.mp hl
  have h₂ := (hw 0 y (by simpa using (abs_nonneg _).trans hx) hy').2
  rw [Q0,score0_eq hl.symm] at h₁
  rw [Q0,score0_eq hk] at h₂
  have hh := h x y l hl.symm
  have h₃ : (seed 0 (ξ (0,N)) : ℝ) ≤ k + (seed y (ξ (t,N)) : ℝ) := by exact_mod_cast he
  have h₄ : (l:ℝ) + seed y (ξ (t,N)) ≤ seed x (ξ (0,N)) := by exact_mod_cast hh
  linarith only [h₃,h₄,abs_le.mp h₁,abs_le.mp h₂]

def freeDrop (x y : ℤ) (E : ℝ) : Set Slice :=
  {ω | E < (seed x ω : ℝ) - seed y ω}

theorem freeDrop_measurable (x y : ℤ) (E : ℝ) : MeasurableSet (freeDrop x y E) :=
  measurableSet_lt measurable_const (by fun_prop)

theorem freeDrop_shift (N : ℝ≥0) (x y : ℤ) (E : ℝ) :
    (clocks N).real (freeDrop x y E) = (clocks N).real (freeDrop 0 (y-x) E) := by
  rw [← (relabel_clocks (Equiv.addRight x) N).measureReal_preimage
    (freeDrop_measurable 0 (y-x) E).nullMeasurableSet]
  simp [freeDrop,Set.preimage,seed_shift]

private theorem freeDrop_le (ht : 0 < t) (hN : t ≤ N) (x : ℤ)
    (hx : |(x:ℝ)| ≤ A) (hr : R * (maxSpeed * spatialWidth t) ≤ A)
    (he : 2*E ≤ B) :
    (clocks N).real (freeDrop 0 x B) ≤ process.real {ξ | ¬FreeCut t N R ξ} +
      (clocks t).real {ω | ¬Window t A E ω} := by
  rw [← (cut_law (sub_zero (N:ℝ))).measureReal_preimage
    (freeDrop_measurable _ _ _).nullMeasurableSet]
  have hh := (cut_law (sub_zero (t:ℝ))).measureReal_preimage
    (window_measurable t A E).compl.nullMeasurableSet
  apply le_trans _ ((measureReal_union_le _ _).trans (add_le_add le_rfl hh.le))
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae _)
  filter_upwards [free_replacement ht hN x hx hr] with ξ hξ h
  by_contra hn
  exact not_lt.mpr ((hξ (by_contra fun e => hn (.inl e))
    (by_contra fun e => hn (.inr e))).trans he) h

theorem geometric_cover (hn : 1 ≤ n) (hN : n ≤ N) (hK : 2 ≤ K) :
    ∃ k : ℕ, ∃ t : ℝ≥0, n ≤ t ∧ t ≤ K*n ∧ K^k*t = N ∧ (k:ℝ) ≤ N := by
  have hn₀ := zero_lt_one.trans_le hn
  have hk : 1 < K := lt_of_lt_of_le (by norm_num) hK
  have hK₀ := zero_lt_one.trans hk
  obtain ⟨k,h₁,h₂⟩ := exists_nat_pow_near ((one_le_div hn₀).mpr hN) hk
  have h₃ : n ≤ N/K^k := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact (le_div_iff₀ hn₀).mp h₁
  have hs : K^k*(N/K^k) = N := mul_div_cancel₀ _ (by positivity)
  refine ⟨k,N/K^k,h₃,?_,hs,?_⟩
  · rw [div_le_iff₀ (by positivity)]
    apply ((div_lt_iff₀ hn₀).mp h₂).le.trans_eq
    ring
  · rw [← hs,NNReal.coe_mul]
    apply le_trans _ (le_mul_of_one_le_right (by positivity)
      (show (1:ℝ) ≤ ↑(N/K^k) by exact_mod_cast hn.trans h₃))
    have h₄ : (k:ℝ≥0) ≤ 2^k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
    exact_mod_cast h₄.trans (pow_le_pow_left₀ (by norm_num) hK k)

/-- Tail bound for differences of flat heights, uniform over the horizon. -/
theorem free_drop_bound (ha : AngularContraction) (hc : CenteredTail) (hg : BetaGrowth)
    (hs : SuperlinearLoss) :
    ∃ C p δ : ℝ, 0 < C ∧ 0 < p ∧ 0 < δ ∧ ∀ᶠ n : ℝ≥0 in atTop,
      ∀ u : ℝ, 1 ≤ u → u ≤ (n:ℝ)^δ → ∀ N : ℝ≥0, n ≤ N →
        ∀ x y : ℤ, |(y:ℝ)-x| ≤ u * spatialWidth n →
          (clocks N).real (freeDrop x y (C*beta n*u^p)) ≤ C*N*exp (-u) := by
  obtain ⟨K,hK,H,L,q,η,hH,hL,hq,hη,hf⟩ := free_motion ha hc hg hs
  have hK' : 1 ≤ K := le_trans (by norm_num) hK
  have hK₁ : (1:ℝ) ≤ K := by exact_mod_cast hK'
  have hd := one_le_mul_of_one_le_of_one_le hH maxSpeed_one
  obtain ⟨B,p,δ,hB,hp,hδ,hw⟩ := window_bounds ha hc hg hd
    (zero_le_one.trans (le_max_right q 1))
  obtain ⟨T,hT⟩ := eventually_atTop.mp hf
  obtain ⟨S,hS⟩ := eventually_atTop.mp hw
  have hK₀ := zero_lt_one.trans_le hK₁
  let C := 2*B*K + 4*L + B
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,p,min η δ,hC,hp,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop T,eventually_ge_atTop S]
    with n hn ht hs' u hu hu' N hN x y hxy
  have hn₀ := zero_lt_one.trans_le hn
  have hu₀ := zero_lt_one.trans_le hu
  obtain ⟨k,t,hnt,hkt,he,hk⟩ := geometric_cover hn hN hK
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
  rw [freeDrop_shift]
  apply le_trans _ ((add_le_add h₁ h₂).trans ?_)
  · apply freeDrop_le ht₀ h₃
    · rw [Int.cast_sub]
      apply hxy.trans
      apply mul_le_mul _ (spatialWidth_mono hn₀ hnt) (spatialWidth_pos hn₀).le
        (mul_nonneg (zero_le_one.trans hd) (by positivity))
      apply le_trans _ (le_mul_of_one_le_left (by positivity) hd)
      simpa using rpow_le_rpow_of_exponent_le hu (le_max_right q 1)
    · rw [show H*u^q*(maxSpeed*spatialWidth t) = H*maxSpeed*u^q*spatialWidth t by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_exponent_le hu (le_max_left _ _)) (zero_le_one.trans hd))
        (spatialWidth_pos ht₀).le
    · calc
        _ ≤ 2*(B*(K*beta n)*u^p) := by
          have hb := (beta_mono ht₀ hkt).trans (beta_scale_upper hn₀ hK')
          gcongr
        _ = (2*B*K)*beta n*u^p := by ring
        _ ≤ _ := larger_error n (by positivity) (by unfold C; linarith) le_rfl hu
  · have h₄ : 3*(k:ℝ)+1 ≤ 4*N := by linarith
    apply le_trans (add_le_add
      (mul_le_mul_of_nonneg_right h₄ (by positivity))
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hB.le hnp) (exp_pos _).le))
    unfold C
    linarith only [(show 0 ≤ 2*B*K*N*exp (-u) by positivity)]

end Response

end
end KPZ
