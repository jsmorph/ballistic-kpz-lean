module

public import KPZ.Fields.Fee

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Real

variable {t : ℝ≥0} {q v : ℝ} {ω : Slice}

theorem angle_small : ∀ᶠ t : ℝ≥0 in atTop, angularWidth t ≤ 0.99 := by
  have hq : 0 < loss 0.99 := by
    have h := profile_edge (a := 0.99) (by norm_num)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 0.99)] at h
    unfold loss
    linarith [tiltSpeed_one,rate_log_lt,speed_lower_ten]
  filter_upwards [eventually_gt_atTop 0,beta_div_tendsto.eventually (gt_mem_nhds hq)]
    with t ht he
  apply le_of_not_gt
  intro h
  exact he.not_ge ((loss_mono (by norm_num : (0.99 : ℝ) ∈ Set.Icc 0 1)
    (width_mem (beta_div_pos ht).le) h.le).trans (loss_width_le (beta_div_pos ht).le))

def Cheap (t : ℝ≥0) (v : ℝ) (ω : Slice) : Prop :=
  ∀ x ∈ cell (cellSize t) 0, ∀ y ∈ cell (cellSize t) 0,
    ∃ k : ℕ, passageScore x y ω = ↑k ∧ speed*t - k ≤ v

theorem Cheap.mono (h : Cheap t v ω) {w : ℝ} (hv : v ≤ w) : Cheap t w ω := by
  intro x hx y hy
  obtain ⟨k,hk,hl⟩ := h x hx y hy
  exact ⟨k,hk,hl.trans hv⟩

theorem cheap_of_accurate (ht : 0 < t) (hq : angularWidth t ≤ q)
    (h : cellAccurate t q v 0 ω) : Cheap t (2*beta t + v) ω := by
  intro x hx y hy
  obtain ⟨hx₀,hx'⟩ := cellSize_mem hx
  obtain ⟨hy₀,hy'⟩ := cellSize_mem hy
  let r := ((y : ℝ)-x)/(t : ℝ)
  have hp := NNReal.coe_pos.mpr ht
  have hr : |r| ≤ angularWidth t := by
    unfold r
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_comm,← spatialWidth,abs_le]
    constructor <;> linarith
  obtain ⟨k,hk,hd⟩ := h x hx y (hr.trans hq)
  have hm := (loss_mono ⟨abs_nonneg r,hr.trans (angularWidth_le_one ht)⟩
    (width_mem (beta_div_pos ht).le) hr).trans (loss_width_le (beta_div_pos ht).le)
  have he : loss |r| = loss r := by
    rcases le_total 0 r with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,loss_even]
  rw [he,le_div_iff₀ hp,mul_comm] at hm
  refine ⟨k,hk,?_⟩
  change |speed*t - (k : ℝ) - t*loss r| ≤ t*loss r/2 + v at hd
  linarith [(abs_le.mp hd).2,beta_pos t]

structure CellCost (t : ℝ≥0) (D : ℝ) (Y : Slice → ℝ) (B : Set Slice) : Prop where
  nonneg : ∀ ω, 0 ≤ Y ω
  integrable : Integrable Y (clocks t)
  mean : (∫ ω, Y ω ∂clocks t) ≤ D * beta t
  measurable : MeasurableSet B
  rare : (clocks t).real B ≤ 1/2
  good (ω : Slice) : ω ∉ B → Cheap t (Y ω) (reverse ω)
  bad (ω : Slice) : ω ∈ B → speed*t ≤ Y ω

theorem cutoff_large {δ : ℝ} (hδ : 0 < δ) {C : ℝ} :
    ∀ᶠ t : ℝ≥0 in atTop, ∃ n : ℕ, (n : ℝ)+1 ≤ (t : ℝ)^δ ∧
      (t : ℝ)^δ ≤ (n : ℝ)+2 ∧ C * exp (-((n : ℝ)+1)) ≤ 1/2 := by
  have ht := (tendsto_rpow_atTop hδ).comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  have he := tendsto_exp_neg_atTop_nhds_zero.const_mul C
  rw [mul_zero] at he
  obtain ⟨r,hr⟩ := eventually_atTop.1 (he.eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2)))
  filter_upwards [ht.eventually_ge_atTop 1,ht.eventually_ge_atTop (r+1)] with t h h'
  change 1 ≤ (t : ℝ)^δ at h
  change r+1 ≤ (t : ℝ)^δ at h'
  let n := ⌊(t : ℝ)^δ⌋₊ - 1
  have hn : (n : ℝ)+1 = (⌊(t : ℝ)^δ⌋₊ : ℝ) := by
    rw [← Nat.cast_succ]
    exact_mod_cast Nat.sub_add_cancel ((Nat.one_le_floor_iff _).mpr h)
  have hl := Nat.lt_floor_add_one ((t : ℝ)^δ)
  refine ⟨n,by rw [hn]; exact Nat.floor_le (zero_le_one.trans h),by linarith,?_⟩
  exact (hr _ (by linarith : r ≤ (n : ℝ)+1)).le


theorem cell_cost (hk : LocalKernel 0.99) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ t : ℝ≥0 in atTop, ∃ Y B, CellCost t D Y B := by
  obtain ⟨C,p,δ,hC,hp,hδ,h⟩ := hk
  let d := ⌈max p (1/δ)⌉₊
  have hd : max p (1/δ) ≤ (d : ℝ) := Nat.le_ceil _
  let A := 2 + C + speed
  have hv := speed_pos
  have hA : 0 < A := by unfold A; positivity
  have hs : 0 ≤ ∑' n, weight d n := tsum_nonneg (weight_nonneg _)
  refine ⟨A*(1+C*∑' n, weight d n),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,h,angle_small,cutoff_large hδ (C := C)]
    with t ht hk hq hcut
  obtain ⟨N,hN,hN',hr⟩ := hcut
  have ht' := zero_lt_one.trans_le ht
  have ht₁ : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hβ := beta_pos t
  let B : ℕ → Set Slice := fun n =>
    {ω | ¬ cellAccurate t 0.99 (C * beta t * ((n : ℝ)+1)^p) 0 (reverse ω)}
  have hm (n : ℕ) : MeasurableSet (B n) :=
    ((cellAccurate_measurable _ _ _ _).compl.preimage (reverse_clocks t).measurable)
  have htB (n : ℕ) (hn : n < N+1) : (clocks t).real (B n) ≤ C * exp (-((n : ℝ)+1)) := by
    have hn' : (n : ℝ) ≤ N := by exact_mod_cast (Nat.le_of_lt_succ hn)
    exact ((reverse_clocks t).measureReal_preimage
      (cellAccurate_measurable _ _ _ _).compl.nullMeasurableSet).le.trans
      (hk _ (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by linarith))
  obtain ⟨hi,he⟩ := fee_mean d hC.le hm htB
  let Y := fun ω => A * beta t * fee d B (N+1) ω
  have hn (ω : Slice) : 0 ≤ Y ω :=
    mul_nonneg (mul_nonneg hA.le hβ.le) (zero_le_one.trans (fee_one _ _ _ _))
  refine ⟨Y,B N,hn,hi.const_mul _,?_,hm N,(htB N (Nat.lt_succ_self _)).trans hr,?_,?_⟩
  · unfold Y
    rw [integral_const_mul,mul_right_comm A _ (beta t)]
    exact mul_le_mul_of_nonneg_left he (by positivity)
  · intro ω hω
    obtain ⟨n,_,hgood,hf⟩ := fee_good d (B := B) (N := N+1)
      (ω := ω) ⟨N,Nat.lt_succ_self _,hω⟩
    have hb : cellAccurate t 0.99 (C * beta t * ((n : ℝ)+1)^p) 0 (reverse ω) :=
      not_not.mp hgood
    apply (cheap_of_accurate ht' hq hb).mono
    have he' := rpow_le_rpow_of_exponent_le (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) n))
      ((le_max_left _ _).trans hd)
    rw [rpow_natCast] at he'
    have h1 := mul_le_mul_of_nonneg_left (he'.trans hf) (mul_nonneg hC.le hβ.le)
    have h2 := mul_le_mul_of_nonneg_left (fee_one d B (N+1) ω)
      (mul_nonneg (show 0 ≤ 2+speed by linarith) hβ.le)
    unfold Y A
    linarith [mul_pos hv hβ]
  · intro ω hω
    have hd' : 1 ≤ δ*(d : ℝ) := by
      rw [mul_comm]
      exact (div_le_iff₀ hδ).mp ((le_max_right _ _).trans hd)
    have hs' : (t : ℝ) ≤ fee d B (N+1) ω := by
      apply le_trans _ (fee_bad d (Nat.lt_succ_self _) hω)
      have hu := rpow_le_rpow_of_exponent_le ht₁ hd'
      rw [rpow_one,rpow_mul t.coe_nonneg,rpow_natCast] at hu
      exact hu.trans (pow_le_pow_left₀ (by positivity) hN' d)
    exact mul_le_mul (le_trans (by unfold A; linarith : speed ≤ A)
      (le_mul_of_one_le_right hA.le (beta_one_le _))) hs' t.coe_nonneg (by positivity)

end
end KPZ.Fields
