module

public import KPZ.EnvelopeBoxes.Saving

@[expose] public section

namespace KPZ.EnvelopeBoxes

open MeasureTheory Filter Topology Real
open scoped NNReal ENNReal Witness
open Calibration Fields PressureBlocks Barrier BoxBounds
noncomputable section

variable {n : ℕ}

private theorem zero_cost :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ i : ℕ, n ≤ i → i ≤ 3*n →
      B i 0 + beta i * exp 1 ≤ 3*(K*beta n) := by
  obtain ⟨D,hD,h⟩ := near_mean angular_contraction Centered.tail beta_growth
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_natCast_atTop_atTop (R:=ℝ≥0)).eventually h)
  refine ⟨D+exp 1+1,le_add_of_nonneg_left (by positivity),?_⟩
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with n hn hn' i hi hi'
  have ht : 0 < (i:ℝ≥0) := Nat.cast_pos.mpr (hn'.trans_le hi)
  have hz := hN i (hn.trans hi) 0 (by simpa using (spatialWidth_pos ht).le)
  have hn₀ : 0 < (n:ℝ≥0) := Nat.cast_pos.mpr hn'
  have hb := (div_le_div_iff₀ (NNReal.coe_pos.mpr ht) (NNReal.coe_pos.mpr hn₀)).mp
    (beta_div_antitone hn₀ (Nat.cast_le.mpr hi))
  have he : beta i ≤ 3 * beta n := by
    apply le_of_mul_le_mul_right _ (NNReal.coe_pos.mpr hn₀)
    exact hb.trans ((mul_le_mul_of_nonneg_left
      (show ((i:ℝ≥0):ℝ) ≤ 3*((n:ℝ≥0):ℝ) by push_cast;exact_mod_cast hi')
      (beta_pos _).le).trans_eq (by ring))
  linarith only [hz,mul_le_mul_of_nonneg_left he (show 0 ≤ D+exp 1 by positivity),beta_pos n]

private theorem far {a : ℝ} (hn : 0 < n) (ha : 0 < a)
    (hm : ∀ i : ℕ, n ≤ i → i ≤ 3*n → B i 0 + beta i * exp 1 ≤ 3*a) :
    ∀ (D : Box) (x y : ℤ), (law D n).real (crossing {x} {y} (96*a)) * |(y:ℝ)-x| ≤
        456 * widthAt n a := by
  intro D x y
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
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
    ∃ K : ℝ, 1 ≤ K ∧ ∀ n : ℕ, 1 ≤ n → ∀ a : ℝ, K*beta n ≤ a →
      ∀ θ : ℝ, 0 < θ → θ ≤ 1/8 → ∀ (D : Box) (x y : ℤ),
      meanFree D n (θ/a) {x} {y} ≤ factor (exp (1/2)+1) := by
  obtain ⟨C,hC,h⟩ := integer_saving (D := 0) le_rfl
  let K := 8*C+20
  have hK : 1 ≤ K := by unfold K; linarith
  refine ⟨K,hK,?_⟩
  intro n hn a ha θ hθ hθ' D x y
  have hb := beta_pos n
  have ha' := (mul_pos (zero_lt_one.trans_le hK) hb).trans_le ha
  refine free_bound_of_savings hθ ha' zero_lt_one (fun u hu => ?_)
  have hu' : 1 ≤ u := le_trans ((le_div_iff₀ (by positivity)).mpr (by linarith)) hu
  have hu₀ := zero_le_one.trans hu'
  have hw : Admissible n (beta n) := ⟨by exact_mod_cast hn,beta_one_le _,by linarith⟩
  have hh (x : ℤ) : Short {x} (0*widthAt n (beta n)) := short_singleton (by simp) _
  apply (crossing_prob (h:=0) (Nat.zero_add n).le D _ _ _).trans
  have hl : -(u*a) ≤ -(K*u)*beta n + 2*speed := by
    linarith only [mul_le_mul_of_nonneg_left ha hu₀,speed_pos]
  apply (measureReal_mono (link_mono Set.Subset.rfl Set.Subset.rfl hl) (measure_ne_top _ _)).trans
  apply (h hw (m := 1) (by simp) {x} {y} (hh x) (hh y) (K*u)).trans
  rw [one_mul]
  apply le_trans (mul_le_mul_of_nonneg_right
    (show 4 ≤ exp 3 by linarith [add_one_le_exp 3]) (exp_pos _).le)
  rw [← exp_add,exp_le_exp]
  unfold K
  linarith only [hu',mul_le_mul_of_nonneg_right hθ' hu₀,
    mul_le_mul_of_nonneg_left hu' (zero_le_one.trans hC)]

private theorem line :
    ∃ K L : ℝ, 1 ≤ K ∧ 0 < L ∧ ∀ᶠ n : ℕ in atTop, ∀ a : ℝ, K*beta n ≤ a →
      ∀ l : ℤ, L * widthAt n a ≤ l → LineBound n l ((1/16)/a) := by
  let p := testMass (-4) (exp (1/2)+1)
  have hp : 0 < p := testMass_pos _ _
  let L := 457/p
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨C,hC,hs⟩ := small_free
  obtain ⟨B,hB,hb⟩ := zero_cost
  let K := max C B
  have hK : 1 ≤ K := hC.trans (le_max_left _ _)
  refine ⟨K,L,hK,hL,?_⟩
  filter_upwards [hb,eventually_gt_atTop 0] with n hf hn a h l hl D x y hxy
  by_contra! hh
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have ha := (mul_pos (zero_lt_one.trans_le hK) (beta_pos n)).trans_le h
  have hw : 0 < widthAt n a := mul_pos hn' (KPZ.width_pos (div_pos ha hn'))
  have h₂ : -((1/16)/a*(96*a)) ≤ -4-2 := by
    rw [mul_left_comm,div_mul_cancel₀ _ ha.ne']
    norm_num
  have h₃ := hs n hn a
    ((mul_le_mul_of_nonneg_right (le_max_left _ _) (beta_pos _).le).trans h) (1/8) (by norm_num) le_rfl D x y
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
    (mul_le_mul h₄ he (mul_pos hL hw).le measureReal_nonneg).trans (far hn ha (fun i hi hi' =>
      (hf i hi hi').trans (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
        (le_max_right _ _) (beta_pos n).le).trans h) (by norm_num))) D x y)
  unfold L at h₅
  rw [← mul_assoc,mul_div_cancel₀ _ hp.ne'] at h₅
  linarith

private theorem unit_cell (x : ℤ) : PressureBlocks.cell 1 x = {x} := by
  ext y
  simp only [PressureBlocks.cell,Set.mem_Ico,mul_one,Set.mem_singleton_iff]
  omega

theorem decay :
    ∃ K M L : ℝ, 1 ≤ K ∧ 1 ≤ L ∧ ∀ᶠ n : ℕ in atTop, ∀ a : ℝ, K*beta n ≤ a →
      ∃ l : ℝ, 0 < l ∧ l ≤ L * widthAt n a ∧ ∀ (D : Box) (x y : ℤ),
        meanFree D n ((1/16)/a) {x} {y} ≤ factor (M - 3 * (1/l) * |(y:ℝ)-x|) := by
  obtain ⟨C,L,hC,hL,hl⟩ := line
  obtain ⟨P,hP,hf⟩ := small_free
  let K := max C (max P speed)
  have hK : 1 ≤ K := hC.trans (le_max_left _ _)
  have hK' : speed ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  let M := exp (1/2)+1
  have hM : 0 ≤ M := by unfold M; positivity
  refine ⟨K,7+2*M,L+1,hK,by linarith,?_⟩
  filter_upwards [hl,eventually_ge_atTop 1, (tendsto_natCast_atTop_atTop (R:=ℝ≥0)).eventually
    ((spatialWidth_tendsto beta_growth).eventually_ge_atTop 1)] with n hl hn hw a ha
  have hb : beta n ≤ a := (le_mul_of_one_le_left (beta_pos n).le hK).trans ha
  have he : Admissible n a := ⟨by exact_mod_cast hn,(beta_one_le _).trans hb,
    by linarith [beta_pos n]⟩
  have hp := he.pos
  have hw' : 1 ≤ widthAt n a := by
    have h₀ := he.time
    rw [NNReal.coe_natCast] at h₀
    have hh : spatialWidth n ≤ widthAt n a := by
      rw [spatialWidth,angularWidth,NNReal.coe_natCast]
      exact mul_le_mul_of_nonneg_left (width_mono (div_pos (beta_pos _) h₀).le
        (div_pos hp h₀).le (div_le_div_of_nonneg_right hb h₀.le)) h₀.le
    exact hw.trans hh
  let l := ⌈L * widthAt n a⌉
  have hlo : L * widthAt n a ≤ (l:ℝ) := Int.le_ceil _
  have hl₀ : 0 < (l:ℝ) := (mul_pos hL (by simpa using he.width_pos : 0 < widthAt n a)).trans_le hlo
  refine ⟨l,hl₀,by linarith [show (l:ℝ) < L * widthAt n a + 1 from Int.ceil_lt_add_one _],?_⟩
  have hb : LocalBound n 1 ((1/16)/a) M := by
    intro D i j
    rw [unit_cell,unit_cell]
    exact hf n hn a ((mul_le_mul_of_nonneg_right ((le_max_left _ _).trans
      (le_max_right _ _)) (beta_pos _).le).trans ha) _ (by norm_num) (by norm_num) D i j
  have hz : (1/16)/a * speed ≤ 1 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hp]
    have hs := (le_mul_of_one_le_right (zero_le_one.trans hK) (beta_one_le n)).trans ha
    linarith [speed_pos]
  have hl' : LineBound n (l * 1) ((1/16)/a) := by
    rw [mul_one]
    exact hl a ((mul_le_mul_of_nonneg_right (le_max_left _ _) (beta_pos _).le).trans ha) l hlo
  intro D x y
  simpa only [unit_cell] using hb.free_decay_with hM zero_lt_one (by positivity) hz
    (by exact_mod_cast hl₀ : 0 < l) hl' D x y

end

end KPZ.EnvelopeBoxes
