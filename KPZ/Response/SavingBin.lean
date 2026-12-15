module

public import KPZ.Response.GainCell
public import KPZ.Response.SiteTails

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Calibration

namespace Force

variable {t K : ℝ≥0} {x : ℤ} {c u a p : ℝ} {ω : Slice}

theorem width_div (ht : 0 < t) (hK : 1 ≤ K) :
    spatialWidth t ≤ (K:ℝ)*spatialWidth (t/K) := by
  have hp := zero_lt_one.trans_le hK
  have h := (spatialWidth_ratio (div_pos ht hp) (div_le_self ht.le hK)).1
  rw [NNReal.coe_div,div_right_comm,div_self (NNReal.coe_pos.mpr ht).ne',
    div_le_div_iff₀ (NNReal.coe_pos.mpr hp) (spatialWidth_pos ht),one_mul,mul_comm] at h
  exact h

theorem beta_div (ht : 0 < t) (hK : 1 ≤ K) : beta t ≤ (K:ℝ)*beta (t/K) := by
  have hp := zero_lt_one.trans_le hK
  have h := beta_ratio (div_pos ht hp) (div_le_self ht.le hK)
  rw [NNReal.coe_div,div_right_comm,div_self (NNReal.coe_pos.mpr ht).ne',
    div_le_div_iff₀ (NNReal.coe_pos.mpr hp) (beta_pos t),one_mul,mul_comm] at h
  exact h

theorem end_bound (ht : 0 < t) (hc : 0 < c) (h : GoodSite t c u 0 ω)
    (he : FreeEnd 0 x ω) (hs : speed*t ≤ seed 0 ω) :
    |(x:ℝ)| ≤ u/c * spatialWidth t := by
  have hh := h.1 _ _ he
  rw [Int.cast_zero,sub_zero] at hh
  have h₁ : costSlope t c * |(x:ℝ)| ≤ u*beta t := by linarith only [hh,hs]
  apply le_of_mul_le_mul_left _ (costSlope_pos ht hc)
  apply h₁.trans_eq
  have hw := spatialWidth_pos ht
  unfold costSlope
  field_simp

theorem high_subset (ht : 0 < t) (hK : 1 ≤ K) (ha : 0 ≤ a) (hu : 0 < u) (hc : 0 < c) :
    saving t (a*beta t) ≤ᵐ[clocks t] {ω | ¬GoodCell t c u 0 ω} ∪
      ⋃ j ∈ window 0 ⌈1+u/c*K⌉₊, reachesCell (cellSize (t/K)) j (speed*t+a*beta t) := by
  filter_upwards [clocks_consistent t,finite_depth t] with ω hω hd
  intro hs
  by_cases hn : GoodCell t c u 0 ω
  · right
    obtain ⟨x,hx⟩ := freeEnd_exists (hd 0)
    have hh : speed*t+a*beta t ≤ seed 0 ω := by
      rw [add_comm]
      exact le_sub_iff_add_le.mp hs
    have hu' := end_bound ht hc (hn _ (zero_mem_cell (cellSize_pos ht))) hx
      ((le_add_of_nonneg_right (mul_nonneg ha (beta_pos _).le)).trans hh)
    have hk := div_pos ht (zero_lt_one.trans_le hK)
    have hw := spatialWidth_pos hk
    let m := cellSize (t/K)
    have hm : 0 < m := cellSize_pos hk
    have he := mem_cell hm x
    have hj := cell_index_bound hm he hw (Nat.le_ceil _)
    have hr : |(x:ℝ)|/spatialWidth (t/K) ≤ u/c*K := by
      rw [div_le_iff₀ hw,mul_assoc]
      exact hu'.trans (mul_le_mul_of_nonneg_left (width_div ht hK) (by positivity))
    have hj' : x / (m : ℤ) ∈ window 0 ⌈1+u/c*K⌉₊ := by
      rw [mem_window,sub_zero,← Nat.cast_le (α := ℝ),cast_abs_int]
      exact (hj.trans (add_le_add_right hr _)).trans (Nat.le_ceil _)
    exact Set.mem_iUnion.mpr ⟨_,Set.mem_iUnion.mpr ⟨hj',x,he,of_score hω (hd 0) hx hh⟩⟩
  exact Or.inl hn

theorem savings_bin (hk : KernelEstimates) (ha : 0 < a) (hp : 0 < p) (hK : 1 ≤ K)
    (h : ∀ᶠ t : ℝ≥0 in atTop, p ≤ (clocks t).real (saving t (a*beta t))) :
    ∃ q : ℝ, 0 < q ∧ ∀ᶠ t : ℝ≥0 in atTop, ∃ j : ℤ,
      q ≤ (clocks t).real (reachesCell (cellSize (t/K)) j (speed*t+a*beta t)) := by
  obtain ⟨c,hc,_,hs⟩ := site_cost_tails hk
  obtain ⟨A,hA,hA'⟩ := hs 1
  let u := 2*A/p
  let J := window 0 ⌈1+u/c*K⌉₊
  have hu : 0 < u := by unfold u; positivity
  have hJ : J.Nonempty := ⟨0,by simp [J]⟩
  have hJ' : 0 < (J.card:ℝ) := by exact_mod_cast hJ.card_pos
  refine ⟨p/2/J.card,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0,h,hA'] with t ht hs he
  have hsub := high_subset ht hK ha.le hu hc
  have h₁ := hs.trans ((ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans
    ((measureReal_union_le _ _).trans (add_le_add (he u hu 0) (measureReal_biUnion_finset_le _ _))))
  by_contra! hn
  have h₂ := Finset.sum_lt_sum_of_nonempty hJ (fun j _ => hn j)
  rw [Finset.sum_const,nsmul_eq_mul,mul_div_cancel₀ _ hJ'.ne'] at h₂
  rw [pow_one,show A/u = p/2 by unfold u; field_simp] at h₁
  linarith only [h₁,h₂]

end Force

end Response

end
end KPZ
