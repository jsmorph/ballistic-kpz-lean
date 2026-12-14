module

public import KPZ.Penalty.Concavity

@[expose] public section

namespace KPZ.Penalty

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Set

variable {Λ m n : ℕ} {x y : ℤ} {u a d q ε : ℝ}

theorem rate_approx (hu : |u| ≤ 1) (hd : d < rate Λ u) :
    ∃ (m : ℕ) (x : ℤ) (a : ℝ), Fits u m x a ∧ d < a*shiftedMean Λ m x := by
  obtain ⟨_,⟨m,x,a,h,rfl⟩,hb⟩ := exists_lt_of_lt_csSup
    (show (rates Λ u).Nonempty from ⟨_,rates_nonempty Λ hu⟩) hd
  exact ⟨m,x,a,h,hb⟩

theorem rate_lower (hu : |u| ≤ 1) (hd : d < rate Λ u) :
    ∀ᶠ n : ℕ in atTop, ∀ x : ℤ, (x:ℝ)/n = u → d < shiftedMean Λ n x / n := by
  obtain ⟨m,y,a,h,ha⟩ := rate_approx hu hd
  have hc := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (shiftedMean Λ m y)
  filter_upwards [eventually_gt_atTop 0,hc.eventually (eventually_lt_nhds (sub_pos.mpr ha))]
    with n hn hc x hx
  have h' : Fits ((x:ℝ)/n) m y a := hx.symm ▸ h
  linarith [h'.sample hn Λ]

theorem rate_limit (Λ : ℕ) (hn : 0 < n) (hx : x.natAbs ≤ n) :
    Tendsto (fun k : ℕ => shiftedMean Λ (k*n) (k*x) / (↑(k*n):ℝ))
      atTop (𝓝 (rate Λ ((x:ℝ)/n))) := by
  have hs : Tendsto (fun k : ℕ => k*n) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_right k hn) tendsto_id
  have he (k : ℕ) (hk : 0 < k) : (((k:ℤ)*x:ℤ):ℝ) / (↑(k*n):ℝ) = (x:ℝ)/n := by
    rw [Int.cast_mul,Int.cast_natCast,Nat.cast_mul,mul_div_mul_left _ _ (by positivity)]
  refine tendsto_order.mpr ⟨fun d hd => ?_,fun d hd => ?_⟩
  · have hr := rate_lower (Fits.at_endpoint hx hn).in_range hd
    filter_upwards [eventually_gt_atTop 0,hs.eventually hr] with k hk hr
    exact hr _ (he k hk)
  · filter_upwards [eventually_gt_atTop 0] with k hk
    apply lt_of_le_of_lt _ hd
    rw [← he k hk,div_le_iff₀ (by positivity : 0 < (↑(k*n):ℝ))]
    apply shifted_le_rate Λ (by positivity)
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_le_mul_left _ hx

theorem rate_near (hu : |u| < 1) (hd : d < rate Λ u) :
    ∃ (m : ℕ) (x : ℤ) (a : ℝ), (∀ᶠ v in 𝓝 u, Fits v m x a) ∧ d < a*shiftedMean Λ m x := by
  obtain ⟨m,x,a,h,ha⟩ := rate_approx hu.le hd
  have hc : ContinuousAt (fun t : ℝ => t*a*shiftedMean Λ m x) 1 := by fun_prop
  have ht : ∀ᶠ t : ℝ in 𝓝[<] 1, 0 < t ∧ t < 1 ∧ d < t*a*shiftedMean Λ m x := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds zero_lt_one),
      self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
        (hc.eventually (eventually_gt_nhds (by simpa using ha : d < 1*a*shiftedMean Λ m x)))]
      with t ht ht' hh
    exact ⟨ht,ht',hh⟩
  obtain ⟨t,ht,ht',hh⟩ := ht.exists
  refine ⟨m,x,t*a,?_,hh⟩
  have hroom : |u-t*a*x|+t*a*m < 1 := by
    have htri := abs_add_le (t*(u-a*x)) ((1-t)*u)
    rw [show t*(u-a*x)+(1-t)*u = u-t*a*x by ring,abs_mul,abs_mul,abs_of_pos ht,
      abs_of_pos (sub_pos.mpr ht')] at htri
    linarith [mul_le_mul_of_nonneg_left h.room ht.le,
      mul_lt_mul_of_pos_left hu (sub_pos.mpr ht')]
  have hcont : ContinuousAt (fun v : ℝ => |v-t*a*x|+t*a*m) u := by fun_prop
  filter_upwards [hcont.eventually (eventually_lt_nhds hroom)] with v hv
  exact ⟨h.endpoint,mul_nonneg ht.le h.nonneg,hv.le⟩

theorem rate_uniform (Λ : ℕ) (hq : q < 1) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x : ℤ, |(x:ℝ)/n| ≤ q →
      rate Λ ((x:ℝ)/n) ≤ shiftedMean Λ n x / n + ε := by
  simp only [abs_le,← mem_Icc]
  apply (isCompact_Icc (a := -q) (b := q)).induction_on
    (p := fun s => ∀ᶠ n : ℕ in atTop, ∀ x : ℤ, (x:ℝ)/n ∈ s →
      rate Λ ((x:ℝ)/n) ≤ shiftedMean Λ n x / n + ε)
  · simp
  · intro s t h ht
    filter_upwards [ht] with n hn x hx using hn x (h hx)
  · intro s t hs ht
    filter_upwards [hs,ht] with n hn hn' x hx using hx.elim (hn x) (hn' x)
  · intro u hu
    have hu' := (abs_le.mpr hu).trans_lt hq
    obtain ⟨m,y,a,h,ha⟩ := rate_near (Λ := Λ) hu'
      (sub_lt_self (rate Λ u) (half_pos hε))
    have hb := (rate_continuousAt Λ hu').eventually
      (eventually_lt_nhds (show rate Λ u < a*shiftedMean Λ m y + ε/2 by linarith))
    obtain ⟨s,hs,hfit⟩ := (h.and hb).exists_mem
    refine ⟨s,mem_nhdsWithin_of_mem_nhds hs,?_⟩
    have hc := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (shiftedMean Λ m y)
    filter_upwards [eventually_gt_atTop 0,hc.eventually (eventually_lt_nhds (half_pos hε))]
      with n hn hc x hx
    obtain ⟨h',hd⟩ := hfit _ hx
    linarith [h'.sample hn Λ]

end
end KPZ.Penalty
