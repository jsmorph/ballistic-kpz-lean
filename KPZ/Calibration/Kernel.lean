module

public import KPZ.Calibration.RegularWidth
public import KPZ.Calibration.Crossing
public import KPZ.UniformScores

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

/-- Section 20, (stfixed) at error fraction 1/2 and (stfar), with departure paths. -/
def KernelBounds (t : ℝ≥0) (R q c C p u : ℝ) (ω : Slice) : Prop :=
  ∀ x y : ℤ, |(x : ℝ)| ≤ R*t → |(y : ℝ)| ≤ R*t →
    let z := ((y : ℝ)-x)/t
    (|z| ≤ q → ∃ k : ℕ, passageScore x y ω = ↑k ∧
      |speed*t - (k : ℝ) - t*loss z| ≤
        t*loss z / 2 + C * beta t * (u + log (2 + |(x : ℝ)| / spatialWidth t))^p) ∧
    (q < |z| → ∀ k : ℕ, passageScore x y ω = ↑k → c*t ≤ speed*t - (k : ℝ))

def KernelEstimates : Prop :=
  ∀ R : ℝ, 0 < R → ∃ q c C p δ : ℝ, 0 < q ∧ q < 1 ∧ 0 < c ∧ 0 < C ∧ 0 < p ∧ 0 < δ ∧
    ∀ᶠ t : ℝ≥0 in atTop, ∀ u : ℝ, 1 ≤ u → u ≤ (t : ℝ)^δ →
      (clocks t).real {ω | ¬KernelBounds t R q c C p u ω} ≤ C * exp (-u)

namespace Calibration

def cellSize (n : ℝ≥0) := ⌈spatialWidth n⌉₊

theorem cellSize_pos {n : ℝ≥0} (hn : 0 < n) : 0 < cellSize n :=
  Nat.ceil_pos.mpr (spatialWidth_pos hn)

theorem cellSize_mem {n : ℝ≥0} {x : ℤ} (hx : x ∈ cell (cellSize n) 0) :
    0 ≤ (x : ℝ) ∧ (x : ℝ) < spatialWidth n := by
  rw [cell,Finset.mem_Ico,zero_mul,zero_add] at hx
  refine ⟨by exact_mod_cast hx.1,?_⟩
  have hh : x.toNat < cellSize n := by omega
  have he : (x.toNat : ℝ) = x := by exact_mod_cast Int.toNat_of_nonneg hx.1
  rw [← he]
  exact Nat.lt_ceil.mp hh

theorem kernel_connections {n : ℝ≥0} (hn : 0 < n) {q c C p u : ℝ}
    (hq : angularWidth n ≤ q) {ω : Slice} (h : KernelBounds n 1 q c C p u ω) :
    ω ∈ connections (cellSize n) n ((2 + C * (u + log 2)^p) * beta n) := by
  intro x hx
  obtain ⟨hx₀,hx'⟩ := cellSize_mem hx
  have hx₁ := hx'.le.trans (spatialWidth_le n)
  have hv : (x : ℝ) / n ≤ angularWidth n :=
    (div_le_iff₀ (NNReal.coe_pos.mpr hn)).mpr (by rw [mul_comm]; exact hx'.le)
  have h₀ := div_nonneg hx₀ n.coe_nonneg
  obtain ⟨k,hk,hd⟩ := (h 0 x (by simp) (by simpa [abs_of_nonneg hx₀] using hx₁)).1
    (by simpa [abs_of_nonneg h₀] using hv.trans hq)
  have hl := (loss_mono ⟨h₀,hv.trans (angularWidth_le_one hn)⟩
    (width_mem (beta_div_pos hn).le) hv).trans (loss_width_le (beta_div_pos hn).le)
  have hl' := (le_div_iff₀ (NNReal.coe_pos.mpr hn)).mp hl
  simp only [Int.cast_zero,sub_zero,abs_zero,zero_div,add_zero] at hd
  exact ⟨k,hk,by linarith [(abs_le.mp hd).2,beta_pos n]⟩

end Calibration

open Calibration

private theorem loss_pos_of_far {q c C p u : ℝ} (hq : 0 < q) (hq' : q < 1) (hc : 0 < c)
    (hb : ∀ᶠ t in atTop, (clocks t).real {ω | ¬KernelBounds t 1 q c C p u ω} ≤ 1/2) :
    0 < loss q := by
  by_contra! h
  have hl := loss_convex.continuousOn_interior
  rw [interior_Icc] at hl
  have ht : ContinuousAt loss q := hl.continuousAt
    (isOpen_Ioo.mem_nhds ⟨by linarith,hq'⟩)
  have hqv : ∀ᶠ v in 𝓝[>] q, v ∈ Set.Ioo q 1 := (nhdsGT_basis q).mem_of_mem hq'
  obtain ⟨v,⟨hv,hv'⟩,hv''⟩ := (hqv.and
    ((ht.eventually (gt_mem_nhds (h.trans_lt (half_pos hc)))).filter_mono
      nhdsWithin_le_nhds)).exists
  obtain ⟨B,hB,hb'⟩ := interior_scores hv' one_pos
  have ht' := NNReal.tendsto_coe_atTop.mpr tendsto_id
  obtain ⟨t,h₁,h₂,h₃,h₄,h₅⟩ := (hb.and ((ht'.eventually_ge_atTop 2).and
    ((ht'.eventually (shapeError_eventually B (half_pos hc))).and
      (((ht'.const_mul_atTop (sub_pos.mpr hv)).eventually (eventually_gt_atTop 1)).and
        ((ht'.const_div_atTop B).eventually (gt_mem_nhds
          (by norm_num : (0 : ℝ) < 1/2))))))).exists
  simp only [id_eq] at h₂ h₃ h₄ h₅
  have htp : 0 < (t : ℝ) := by linarith
  let x := ⌊v*(t : ℝ)⌋
  have hx : q*t < (x : ℝ) := by
    linarith [Int.lt_floor_add_one (v*(t : ℝ))]
  have hx' : |(x : ℝ)| ≤ v*t := by
    rw [abs_of_pos ((mul_pos hq htp).trans hx)]
    exact Int.floor_le _
  have he : interiorFailure v t B ∪ {ω | ¬KernelBounds t 1 q c C p u ω} = Set.univ := by
    apply Set.eq_univ_of_forall
    intro ω
    apply or_iff_not_imp_left.mpr
    intro hω hK
    have ha : Accurate x t B ω := by_contra fun hn => hω ⟨x,hx',hn⟩
    obtain ⟨k,hk,ha'⟩ := ha
    have hz : q < (x : ℝ) / t := (lt_div_iff₀ htp).mpr hx
    rw [abs_of_pos ((mul_pos hq htp).trans hx)] at hx'
    have hh := (hK 0 x (by simp) (by
      rw [abs_of_pos ((mul_pos hq htp).trans hx)]
      exact hx'.trans (mul_le_mul_of_nonneg_right hv'.le htp.le))).2
      (by simpa [abs_of_pos (hq.trans hz)] using hz) k hk
    have hle := (div_le_iff₀ htp).mpr hx'
    have hv₀ := hq.trans hv
    have hh' := (loss_mono ⟨(hq.trans hz).le,hle.trans hv'.le⟩
      ⟨hv₀.le,hv'.le⟩ hle).trans_lt hv''
    have hsmall := mul_lt_mul_of_pos_right hh' htp
    unfold loss at hsmall
    unfold scoreShape at ha'
    linarith [(abs_le.mp ha').1]
  have hB' := hb' t h₂
  rw [rpow_neg htp.le,rpow_one,← div_eq_mul_inv] at hB'
  have hu := (measureReal_union_le (μ := clocks t) _ _).trans (add_le_add hB' h₁)
  rw [he,probReal_univ] at hu
  linarith

theorem KernelEstimates.crossing (h : KernelEstimates) : Crossing cellSize := by
  obtain ⟨q,c,C,p,δ,hq,hq',hc,hC,_,hδ,hk⟩ := h 1 one_pos
  have hu' := tendsto_exp_neg_atTop_nhds_zero.const_mul C
  rw [mul_zero] at hu'
  obtain ⟨u,hu,h'⟩ := ((eventually_ge_atTop 1).and
    (hu'.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2)))).exists
  have hlog : 0 < u + log 2 :=
    add_pos_of_pos_of_nonneg (zero_lt_one.trans_le hu) (log_nonneg (by norm_num))
  have ht := (tendsto_rpow_atTop hδ).comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  have hl : 0 < loss q := loss_pos_of_far (C := C) (p := p) (u := u) hq hq' hc (by
    filter_upwards [hk,ht.eventually_ge_atTop u] with n hK hs
    exact (hK u hu hs).trans h'.le)
  refine ⟨2+C*(u+log 2)^p,1/2,by positivity,by norm_num,?_⟩
  filter_upwards [eventually_gt_atTop 0,hk,ht.eventually_ge_atTop u,
    beta_div_tendsto.eventually (gt_mem_nhds hl)] with n hn hK hs hl'
  have hw : angularWidth n < q := lt_of_not_ge fun he =>
    hl'.not_ge ((loss_mono ⟨hq.le,hq'.le⟩ (width_mem (beta_div_pos hn).le) he).trans
      (loss_width_le (beta_div_pos hn).le))
  refine ⟨cellSize_pos hn,?_⟩
  have hle : (clocks n).real (connections (cellSize n) n ((2+C*(u+log 2)^p)*beta n))ᶜ ≤
      C * exp (-u) := by
    refine le_trans (measureReal_mono ?_) (hK u hu hs)
    exact fun _ hω h'' => hω (kernel_connections hn hw.le h'')
  rw [probReal_compl_eq_one_sub (connections_measurable _ _ _)] at hle
  linarith

end
end KPZ
