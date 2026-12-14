module

public import KPZ.Fields.FanAssembly

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Real

def windowSize (t : ℝ≥0) := 2 * cellSize t + 1

theorem window_pos (t : ℝ≥0) : 0 < windowSize t := Nat.succ_pos _

theorem window_cell (t : ℝ≥0) :
    cell (windowSize t) 0 = Finset.Icc (0 : ℤ) (2 * cellSize t) := by
  ext x
  simp only [windowSize,cell,Finset.mem_Ico,Finset.mem_Icc,zero_mul,zero_add]
  omega

theorem window_sites {x : ℤ} {t : ℝ≥0} (hx : x ∈ cell (windowSize t) 0) :
    ∃ i : Fin (windowSize t), Fan.site i = x := by
  simp only [cell,Finset.mem_Ico,zero_mul,zero_add] at hx
  exact ⟨⟨x.toNat,by omega⟩,Int.toNat_of_nonneg hx.1⟩

theorem window_le (hg : BetaGrowth) :
    ∀ᶠ t : ℝ≥0 in atTop, (windowSize t : ℝ) ≤ 5 * spatialWidth t := by
  filter_upwards [(spatialWidth_tendsto hg).eventually_ge_atTop 1] with t ht
  unfold windowSize cellSize
  push_cast
  linarith [Nat.ceil_lt_add_one (zero_le_one.trans ht)]

theorem FanTail.crossing (h : FanTail) (hg : BetaGrowth) : Crossing windowSize := by
  obtain ⟨C,p,δ,hC,_,hδ,hh⟩ := h
  have he := tendsto_exp_neg_atTop_nhds_zero.const_mul C
  rw [mul_zero] at he
  obtain ⟨u,hu,he⟩ := ((eventually_ge_atTop 1).and
    (he.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2)))).exists
  have hu' := zero_lt_one.trans_le hu
  refine ⟨C*u^p,1/2,by positivity,by norm_num,?_⟩
  have ht := (tendsto_rpow_atTop hδ).comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  filter_upwards [hh,window_le hg,ht.eventually_ge_atTop u] with t h hW hl
  have h₁ := (h _ hu hl (windowSize t)
    (hW.trans (by linarith [show 0 ≤ (windowSize t : ℝ) by positivity]))).1
  have h₂ : (clocks t).real (connections (windowSize t) t (C*u^p*beta t))ᶜ ≤ C * exp (-u) := by
    apply le_trans _ h₁
    apply measureReal_mono _ (measure_ne_top _ _)
    intro ω hω hw
    apply hω
    intro x hx
    obtain ⟨i,rfl⟩ := window_sites hx
    rw [mul_right_comm C]
    exact hw i
  rw [probReal_compl_eq_one_sub (connections_measurable _ _ _)] at h₂
  exact ⟨window_pos _,by linarith⟩

def UpperWindow (t : ℝ≥0) (e : ℝ) (ω : Slice) : Prop :=
  ∀ x ∈ cell (windowSize t) 0, ∀ y ∈ cell (windowSize t) 0, Affordable t x y e ω

theorem FanTail.upper (h : FanTail) (hg : BetaGrowth) :
    ∃ C p δ : ℝ, 0 < C ∧ 0 < p ∧ 0 < δ ∧ ∀ᶠ t : ℝ≥0 in atTop,
      ∀ u : ℝ, 1 ≤ u → u ≤ (t : ℝ)^δ →
        (clocks t).real {ω | ¬UpperWindow t (C * beta t * u^p) ω} ≤ C * exp (-u) := by
  obtain ⟨C,p,δ,hC,hp,hδ,hh⟩ := h
  have ht : Tendsto (fun t : ℝ≥0 => t/2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  refine ⟨2*C,p,δ/2,by positivity,hp,by positivity,?_⟩
  filter_upwards [ht.eventually hh,window_le hg,eventually_ge_atTop 4]
    with t h hW hl u hu hu'
  have hl' : 4 ≤ (t : ℝ) := by exact_mod_cast hl
  have ht' : 0 < t := lt_of_lt_of_le (by norm_num) hl
  have hu₀ := zero_lt_one.trans_le hu
  have hp₀ := NNReal.coe_pos.mpr ht'
  have hv : 0 < t/2 := by positivity
  have ht₂ : t/2 ≤ t := half_le_self (by positivity)
  have hW' : (windowSize t : ℝ) ≤ 10 * spatialWidth (t/2) := by
    have he := Fan.width_lower ht' 1
    rw [Fan.duration,pow_one,pow_one] at he
    linarith
  have hu₂ : u ≤ ((t/2 : ℝ≥0) : ℝ)^δ := by
    rw [NNReal.coe_div,NNReal.coe_ofNat]
    rw [show δ/2 = (1/2)*δ by ring,rpow_mul hp₀.le,← sqrt_eq_rpow] at hu'
    apply hu'.trans
    apply rpow_le_rpow (sqrt_nonneg _) _ hδ.le
    rw [sqrt_le_iff]
    exact ⟨by positivity,by nlinarith⟩
  obtain ⟨h₁,h₂⟩ := h _ hu hu₂ _ hW'
  let I := Fin (windowSize t)
  have hf := (h₂.reindex (Prod.fst : I × I → I)).append (h₁.reindex (Prod.snd : I × I → I))
  rw [add_halves,← two_mul,← two_mul,← mul_assoc 2 C (exp (-u))] at hf
  apply le_trans _ hf
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hw hw'
  apply hw
  intro x hx y hy
  obtain ⟨i,rfl⟩ := window_sites hx
  obtain ⟨j,rfl⟩ := window_sites hy
  apply (hw' (i,j)).mono
  have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (beta_mono hv ht₂) hC.le)
    (rpow_pos_of_pos hu₀ p).le
  linarith only [hb]

end
end KPZ.Fields
