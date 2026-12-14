module

public import KPZ.EdgeGap
public import KPZ.Calibration.Kernel

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

open scoped ENNReal

def farFailure (t : ℝ≥0) (R q c : ℝ) : Set Slice :=
  {ω | ∃ (x y : ℤ) (k : ℕ), |(x : ℝ)| ≤ R*t ∧ q < |((y : ℝ)-x)/t| ∧
    passageScore x y ω = ↑k ∧ speed*t - (k : ℝ) < c*t}

theorem tilted_from_score (p : ℝ) {x y : ℤ} {k : ℕ} {ω : Slice} (hd : FiniteDepth ω x)
    (hk : passageScore x y ω = ↑k) : (k : ℝ) + p*((y : ℝ)-x) ≤ tilted p x ω := by
  obtain ⟨B,w,hw,he,hs⟩ := score_has_path hk
  rw [endpoint_disp] at he
  rw [← he,Int.cast_add,add_sub_cancel_left,← hs]
  exact (hw.le_tiltBest p).trans (hd.le_tilted p B)

theorem tilted_upper_tail {z C r b p : ℝ} (hz : 0 < z) (t : ℝ≥0) (x : ℤ)
    (h : (∫ ω, exp (z * tilted p 0 ω) ∂clocks t) ≤ C * exp (r*t)) :
    (clocks t).real {ω | b*t ≤ tilted p x ω} ≤ C * exp ((r-z*b)*t) := by
  have he := integral_preserving (relabel_clocks (Equiv.addRight x) t)
    (f := fun ω => exp (z * tilted p 0 ω)) (by fun_prop)
  simp only [tilted_shift,zero_add] at he
  have hl := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ => (exp_pos _).le) (tilted_exp_integrable p x t hz.le)
    (exp (z*(b*t)))
  rw [he] at hl
  simp only [exp_le_exp,mul_le_mul_iff_right₀ hz] at hl
  rw [sub_mul,mul_assoc,exp_sub,← mul_div_assoc,le_div_iff₀ (exp_pos _),mul_comm]
  exact hl.trans h

private def tiltFailure (t : ℝ≥0) (x : ℤ) : Set Slice :=
  {ω | 2.94*t ≤ tilted 1 x ω} ∪ {ω | 2.94*t ≤ tilted (-1) x ω}

private theorem tiltFailure_bound :
    ∃ A a : ℝ, 0 < A ∧ 0 < a ∧ ∀ t : ℝ≥0, ∀ x : ℤ,
      (clocks t).real (tiltFailure t x) ≤ A * exp (-a*t) := by
  obtain ⟨C,hC,h⟩ := tilted_growth
  have hz : 0 < log (7/5) := Tilt.log_pos
  have hgap := (div_lt_iff₀ hz).mp rate_log_lt
  refine ⟨2*C,log (7/5)*2.94 - 247/250,by positivity,by linarith,?_⟩
  intro t x
  rw [neg_sub,two_mul,add_mul]
  exact (measureReal_union_le _ _).trans
    (add_le_add (tilted_upper_tail hz t x (h t).2)
      (tilted_upper_tail hz t x ((h t).1.le.trans (h t).2)))

private theorem far_subset {R q c : ℝ} (hgap : 2.94 + c ≤ speed + q)
    {t : ℝ≥0} (ht : 0 < t) :
    farFailure t R q c ≤ᵐ[clocks t] ⋃ x ∈ window 0 ⌊R*t⌋₊, tiltFailure t x := by
  filter_upwards [finite_depth t] with ω hd
  rintro ⟨x,y,k,hx,hy,hk,hc⟩
  have hx' : x ∈ window 0 ⌊R*t⌋₊ := by
    rw [mem_window,sub_zero]
    exact Nat.le_floor (by rw [cast_abs_int]; exact hx)
  refine Set.mem_iUnion.mpr ⟨x,Set.mem_iUnion.mpr ⟨hx',?_⟩⟩
  have ht' := NNReal.coe_pos.mpr ht
  rw [abs_div,abs_of_pos ht',lt_div_iff₀ ht'] at hy
  have hgap' := mul_le_mul_of_nonneg_right hgap ht'.le
  rcases le_total 0 ((y : ℝ)-x) with h|h
  · rw [abs_of_nonneg h] at hy
    exact Or.inl (le_trans (by linarith) (tilted_from_score 1 (hd x) hk))
  · rw [abs_of_nonpos h] at hy
    exact Or.inr (le_trans (by linarith) (tilted_from_score (-1) (hd x) hk))

theorem far_direction {R q c : ℝ} (hR : 0 < R) (hgap : 2.94 + c ≤ speed + q) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ t in atTop, (clocks t).real (farFailure t R q c) ≤ exp (-a*t) := by
  obtain ⟨A,a,hA,ha,h⟩ := tiltFailure_bound
  let M := (2*R+1)*A
  have ht := NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hh := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 _ (half_pos ha)).comp ht).const_mul M
  rw [mul_zero] at hh
  refine ⟨a/2,half_pos ha,?_⟩
  filter_upwards [eventually_ge_atTop 1,hh.eventually (gt_mem_nhds zero_lt_one)] with t ht' he
  have ht₁ : (1 : ℝ) ≤ t := by exact_mod_cast ht'
  have ht₀ := zero_lt_one.trans_le ht'
  simp only [Function.comp_apply,id_eq,rpow_one] at he
  apply le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae (far_subset hgap ht₀)))
  apply le_trans (measureReal_biUnion_finset_le _ _)
  apply le_trans (Finset.sum_le_sum (fun x _ => h t x))
  rw [Finset.sum_const,nsmul_eq_mul,window_card]
  push_cast
  have hm : 2*(⌊R*t⌋₊ : ℝ)+1 ≤ (2*R+1)*t := by
    linarith [Nat.floor_le (show 0 ≤ R*t by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_right hm (by positivity))
  calc
    _ = M * (t * exp (-(a/2)*t)) * exp (-(a/2)*t) := by
      unfold M
      rw [show -a*(t : ℝ) = -(a/2)*t + -(a/2)*t by ring,exp_add]
      ring
    _ ≤ _ := mul_le_of_le_one_left (exp_pos _).le he.le

end
end KPZ
