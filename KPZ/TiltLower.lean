module

public import KPZ.TiltMean
public import KPZ.Scores
public import KPZ.Support.Dual

@[expose] public section

namespace KPZ

open MeasureTheory Real Filter Topology
open scoped NNReal ENNReal
noncomputable section

theorem tiltSpeed_nonneg (p : ℝ) : 0 ≤ tiltSpeed p :=
  ge_of_tendsto (tilt_limit p) (Eventually.of_forall fun t =>
    div_nonneg (tiltMean_nonneg p t) t.coe_nonneg)

theorem tilt_from_point (p : ℝ) {x : ℤ} {k : ℕ} {ω : Slice} (hd : FiniteDepth ω 0)
    (hk : passageScore 0 x ω = ↑k) : (k : ℝ) + p*x ≤ tilted p 0 ω := by
  obtain ⟨B,w,hw,e,s⟩ := score_has_path hk
  rw [endpoint_disp,zero_add] at e
  rw [← s,← e]
  exact (hw.le_tiltBest p).trans (hd.le_tilted p B)

theorem tilt_lower_test (p : ℝ) {t : ℝ≥0} (ht : 0 < t) {x : ℤ} {q C c : ℝ}
    (hc : 0 ≤ c) (hx : |(x : ℝ)| ≤ q*t)
    (hh : c*(t : ℝ) ≤ scoreShape x t + p*x - C*shapeError t)
    (hb : (clocks t).real (interiorFailure q t C) ≤ C / t) :
    c * (1-C/t) ≤ tiltSpeed p := by
  let S := {ω | c*(t : ℝ) ≤ tilted p 0 ω}
  have hu : 1-C/t ≤ (clocks t).real S := by
    apply le_trans (sub_le_sub le_rfl hb)
    rw [← probReal_compl_eq_one_sub (interiorFailure_measurable q t C)]
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [finite_depth t] with ω hd
    intro h
    have ha : Accurate x t C ω := by_contra fun hn => h ⟨x,hx,hn⟩
    obtain ⟨k,hk,he⟩ := ha
    exact le_trans (by linarith [(abs_le.mp he).1]) (tilt_from_point p (hd 0) hk)
  have hm := mul_meas_ge_le_integral_of_nonneg
    (f := tilted p 0) ((finite_depth t).mono fun _ h => (h 0).tilted_nonneg p)
    (tilted_integrable p 0 t) (c*t)
  apply le_of_mul_le_mul_right _ (NNReal.coe_pos.mpr ht)
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_left hu (by positivity)).trans (hm.trans (tiltMean_le _ _))

theorem dual_le_tiltSpeed (p : ℝ) : dual p ≤ tiltSpeed p := by
  apply dual_le_of_interior
  intro b hb
  by_contra! h
  obtain ⟨c,hc,hl⟩ := exists_between h
  obtain ⟨q,hq,hq'⟩ := exists_between hb
  obtain ⟨C,_,hC⟩ := interior_scores hq' zero_lt_one
  have hsum := ((profile_continuousAt hb).tendsto.comp (roundX b)).add ((roundX b).const_mul p)
  have hsmall := (shapeError_sublinear.comp tendsto_natCast_atTop_atTop).const_mul C
  have hdir := hsum.sub hsmall
  rw [mul_zero,sub_zero] at hdir
  have ht := (((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop C).const_sub 1).const_mul c
  rw [sub_zero,mul_one] at ht
  apply hc.not_ge
  apply le_of_tendsto ht
  filter_upwards [eventually_ge_atTop 2,(roundX b).abs.eventually_le_const hq,
    hdir.eventually (lt_mem_nhds hl)] with n hn hx hh
  have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let x := ⌊(n : ℝ)*b⌋
  have hm : |(x : ℝ)| ≤ q*(n : ℝ) := by
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp] at hx
    exact hx
  apply tilt_lower_test p (t := n) (by positivity) ((tiltSpeed_nonneg p).trans hc.le) (q := q)
    (x := x) (by simpa)
  · rw [NNReal.coe_natCast,scoreShape]
    change c < profile (x / (n : ℝ)) + p * (x / (n : ℝ)) - C * (shapeError n / n) at hh
    rw [← mul_div_assoc,← mul_div_assoc] at hh
    have he := mul_le_mul_of_nonneg_right hh.le hp.le
    rw [sub_mul,add_mul,div_mul_cancel₀ _ hp.ne',div_mul_cancel₀ _ hp.ne'] at he
    linarith
  · have he := hC n (by exact_mod_cast hn)
    simpa [rpow_neg hp.le,div_eq_mul_inv] using he

end
end KPZ
