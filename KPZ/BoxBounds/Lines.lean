module

public import KPZ.BoxBounds.Savings

@[expose] public section

namespace KPZ.BoxBounds

open MeasureTheory Filter Topology Real
open scoped NNReal ENNReal
open Calibration Fields PressureBlocks Barrier
noncomputable section

variable {n : ℕ} {t : ℝ≥0} {r a b A R u : ℝ} {x y : ℤ}

open scoped Witness

private theorem zero_cost :
    ∀ᶠ n : ℕ in atTop, ∀ i : ℕ, n ≤ i → i ≤ 3*n →
      B i 0 + beta i * exp 1 ≤ 3*(n:ℝ)^(45/100:ℝ) := by
  obtain ⟨D,_,h⟩ := near_mean angular_contraction Centered.tail beta_growth
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_natCast_atTop_atTop (R:=ℝ≥0)).eventually
    (h.and (beta_power (d := 45/100) (by norm_num) (D + exp 1))))
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with n hn hn' i hi hi'
  have ht : 0 < (i:ℝ≥0) := Nat.cast_pos.mpr (hn'.trans_le hi)
  obtain ⟨hb,ha⟩ := hN i (hn.trans hi)
  have hz := hb 0 (by simpa using (spatialWidth_pos ht).le)
  simp only [NNReal.coe_natCast] at ha
  refine le_trans (b := (i:ℝ)^(45/100:ℝ)) (by linarith) ?_
  refine (rpow_le_rpow (by positivity) (show (i:ℝ) ≤ 3*n by exact_mod_cast hi')
    (by norm_num : (0:ℝ) ≤ 45/100)).trans ?_
  rw [mul_rpow (by norm_num) (by positivity)]
  exact mul_le_mul_of_nonneg_right (rpow_le_self_of_one_le (by norm_num) (by norm_num))
    (by positivity)

private theorem far :
    ∀ᶠ n : ℕ in atTop, ∀ a : ℝ, (n:ℝ)^(45/100:ℝ) ≤ a →
      ∀ (D : Box) (x y : ℤ), (law D n).real (crossing {x} {y} (96*a)) * |(y:ℝ)-x| ≤
        456 * widthAt n a := by
  filter_upwards [zero_cost,eventually_gt_atTop 0] with n hm hn a h D x y
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have ha : 0 < a := lt_of_lt_of_le (by positivity) h
  have hv (i : ℕ) (hi : n ≤ i) (hi' : i ≤ 3*n) (z : ℤ) :
      1/2 ≤ (clocks i).real (offer i z z (6*a)) := by
    by_cases hr : 6*a ≤ speed*(i:ℝ)
    · apply offer_half (Nat.cast_pos.mpr (hn.trans_le hi)) (by positivity) (by simpa)
      rw [sub_self]
      linarith [hm i hi hi']
    have he : offer i z z (6*a) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro ω
      exact ⟨∅,0,Leg.wait _ _,by simpa using lt_of_not_ge hr⟩
    rw [he,probReal_univ]
    norm_num
  have hc : (law D n).real (crossing {x} {y} (96*a)) ≤
      4*(clocks (3*n:ℕ)).real (offer (3*n:ℕ) x y (108*a)) :=
    attach_window (h := n) (s := 6*a) (by omega) D
      (fun i hi hi' => hv _ hi (by omega) _) (fun i hi hi' => hv _ (by omega) (by omega) _)
      (by linarith)
  set W := widthAt n a
  have hW : 0 < W := mul_pos hn' (KPZ.width_pos (div_pos ha hn'))
  have ht : 0 < ((3*n:ℕ):ℝ≥0) := by positivity
  have he : (tiltSpeed (a/W)-speed) * (((3*n:ℕ):ℝ≥0):ℝ) ≤ 3*a := by
    have hh : tiltSpeed (a/W) ≤ speed+a/n := tilt_width ha hn'
    rw [NNReal.coe_natCast,Nat.cast_mul,Nat.cast_ofNat]
    apply (mul_le_mul_of_nonneg_right (show tiltSpeed (a/W)-speed ≤ a/n by linarith)
      (by positivity : 0 ≤ (3:ℝ)*n)).trans
    rw [mul_left_comm,div_mul_cancel₀ _ hn'.ne']
  have hf := tilt_cost ht (by positivity : 0 ≤ 108*a) x y (a/W)
  rw [← mul_assoc,mul_comm _ (a/W),mul_assoc] at hf
  apply (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans
  rw [mul_assoc]
  apply le_of_mul_le_mul_left _ (div_pos ha hW)
  rw [mul_left_comm _ 4,mul_left_comm _ 456,div_mul_cancel₀ _ hW.ne']
  linarith [hm (3*n) (by omega) le_rfl]

private theorem small_free :
    ∀ᶠ n : ℕ in atTop, ∀ a : ℝ, (n:ℝ)^(45/100:ℝ) ≤ a →
      ∀ θ : ℝ, 0 < θ → θ ≤ 1/8 → ∀ (D : Box) (x y : ℤ),
      meanFree D n (θ/a) {x} {y} ≤ factor (exp (1/2)+1) := by
  filter_upwards [saves 0,eventually_gt_atTop 0] with n hs hn a h θ hθ hθ' D x y
  have ha : 0 < a := lt_of_lt_of_le (by positivity) h
  refine free_bound_of_savings hθ ha zero_lt_one (fun u hu => ?_)
  have hu' : 1 ≤ u := le_trans ((le_div_iff₀ (by positivity)).mpr (by linarith)) hu
  have hu₀ := zero_le_one.trans hu'
  apply (crossing_prob (h:=0) (Nat.zero_add n).le D _ _ _).trans
  apply (measureReal_mono (link_mono Set.Subset.rfl Set.Subset.rfl
    (neg_le_neg (mul_le_mul_of_nonneg_left h hu₀))) (measure_ne_top _ _)).trans
  have he := hs {x} {y} (Or.inl ⟨x,rfl⟩) u hu'
  rw [pow_zero,one_mul] at he
  rw [one_mul]
  exact he.trans (exp_le_exp.mpr (by nlinarith))

private theorem line :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ n : ℕ in atTop, ∀ a : ℝ, (n:ℝ)^(45/100:ℝ) ≤ a →
      ∀ l : ℤ, L * widthAt n a ≤ l → LineBound n l ((1/16)/a) := by
  let p := testMass (-4) (exp (1/2)+1)
  have hp : 0 < p := testMass_pos _ _
  let L := 457/p
  have hL : 0 < L := by unfold L; positivity
  refine ⟨L,hL,?_⟩
  filter_upwards [small_free,far,eventually_gt_atTop 0] with n hm hf hn a h l hl D x y hxy
  by_contra! hh
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have ha : 0 < a := lt_of_lt_of_le (by positivity) h
  have hw : 0 < widthAt n a := mul_pos hn' (KPZ.width_pos (div_pos ha hn'))
  have h₂ : -((1/16)/a*(96*a)) ≤ -4-2 := by
    rw [mul_left_comm,div_mul_cancel₀ _ ha.ne']
    norm_num
  have h₃ := hm a h (1/8) (by norm_num) le_rfl D x y
  rw [show (1/8:ℝ)/a = 2*((1/16)/a) by ring] at h₃
  have h₄ := large_free (by positivity) h₂ hh h₃
  have he : L*widthAt n a ≤ |(y:ℝ)-x| := by
    apply hl.trans
    rw [← Int.cast_sub,← Int.cast_abs]
    apply Int.cast_le.mpr
    rcases hxy with h|h
    · exact (show l ≤ y-x by omega).trans (le_abs_self _)
    · exact (show l ≤ -(y-x) by omega).trans (neg_le_abs _)
  have h₅ : p*(L*widthAt n a) ≤ 456*widthAt n a :=
    (mul_le_mul h₄ he (mul_pos hL hw).le measureReal_nonneg).trans (hf a h D x y)
  unfold L at h₅
  rw [← mul_assoc,mul_div_cancel₀ _ hp.ne'] at h₅
  linarith
private theorem unit_cell (x : ℤ) : PressureBlocks.cell 1 x = {x} := by
  ext y
  simp only [PressureBlocks.cell,Set.mem_Ico,mul_one,Set.mem_singleton_iff]
  omega

theorem decay :
    ∃ M L : ℝ, 1 ≤ L ∧ ∀ᶠ n : ℕ in atTop, ∀ a : ℝ, (n:ℝ)^(45/100:ℝ) ≤ a →
      ∃ l : ℝ, 0 < l ∧ l ≤ L * widthAt n a ∧ ∀ (D : Box) (x y : ℤ),
        meanFree D n ((1/16)/a) {x} {y} ≤ factor (M - 3 * (1/l) * |(y:ℝ)-x|) := by
  obtain ⟨L,hL,hl⟩ := line
  let M := exp (1/2)+1
  have hM : 0 ≤ M := by unfold M; positivity
  refine ⟨7+2*M,L+1,by linarith,?_⟩
  filter_upwards [hl,small_free,eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (width_large 1),
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 45/100)).comp tendsto_natCast_atTop_atTop
      ).eventually_ge_atTop speed] with n hl hf hn hw hs a ha
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans_le hn'
  have he : Scale (a / √(n:ℝ)) n a := ⟨hn',ha,by rw [div_mul_cancel₀ _ (by positivity)]⟩
  have hp := he.pos
  have hW := hw _ _ he
  let l := ⌈L * widthAt n a⌉
  have hlo : L * widthAt n a ≤ (l:ℝ) := Int.le_ceil _
  have hl₀ : 0 < (l:ℝ) := (mul_pos hL he.width_pos).trans_le hlo
  refine ⟨l,hl₀,by linarith [show (l:ℝ) < L * widthAt n a + 1 from Int.ceil_lt_add_one _],?_⟩
  have hb : LocalBound n 1 ((1/16)/a) M := by
    intro D i j
    rw [unit_cell,unit_cell]
    exact hf a ha _ (by norm_num) (by norm_num) D i j
  have hz : (1/16)/a * speed ≤ 1 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hp]
    change speed ≤ (n:ℝ)^(45/100:ℝ) at hs
    linarith
  have hl' : LineBound n (l * 1) ((1/16)/a) := by
    rw [mul_one]
    exact hl a ha l hlo
  intro D x y
  simpa only [unit_cell] using hb.free_decay_with hM zero_lt_one (by positivity) hz
    (by exact_mod_cast hl₀ : 0 < l) hl' D x y

end

end KPZ.BoxBounds
