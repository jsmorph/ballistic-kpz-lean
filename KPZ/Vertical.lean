module

public import KPZ.MeanPassageTimes
public import KPZ.LawOfLargeNumbers

@[expose] public section

namespace KPZ

open MeasureTheory Filter Real Topology
open scoped NNReal ENNReal
noncomputable section

theorem shape_vertical {y : ℝ} (hy : 0 ≤ y) : shape 0 y = y * shape 0 1 := by
  simpa using shape_smul 0 zero_le_one hy

theorem shape_min (x : ℝ) {y : ℝ} (hy : 0 ≤ y) : shape 0 y ≤ shape x y := by
  have h := shape_subadd x (-x) hy hy
  rw [add_neg_cancel,shape_even x hy,← two_mul y,shape_vertical (by positivity)] at h
  rw [shape_vertical hy]
  linarith

theorem vertical_pos : 0 < shape 0 1 :=
  (one_div_pos.mpr speed_pos).trans_le (shape_lower_y 0 zero_le_one)

theorem point_early (t : ℝ≥0) (x : ℤ) (k : ℕ) {u : ℝ} (hu : 0 < u) (h : t + u ≤ mu x k) :
    arrival x k t ≤ exp (-(u^2) / (4*(t+2*u))) := by
  obtain ⟨z,hz,he⟩ := Target.early_exponent t.coe_nonneg hu (le_refl ((t : ℝ)+u))
  rw [show (t : ℝ)+u+u = t+2*u by ring] at he
  have hp := (point_reachable x k).early t hz
  apply le_trans (ENNReal.toReal_mono ENNReal.ofReal_ne_top hp)
  rw [ENNReal.toReal_ofReal (exp_pos _).le]
  exact exp_monotone ((sub_le_sub le_rfl (mul_le_mul_of_nonneg_left h hz)).trans he)

theorem point_late (t : ℝ≥0) (x : ℤ) (k : ℕ) {u : ℝ} (hu : 0 < u) (h : mu x k + u ≤ t) :
    (clocks t).real {ω | ¬(point x k).arrived ω} ≤ exp (-(u^2) / (4*t)) := by
  have hp := (point_reachable x k).late_tail t hu h
  apply le_trans (ENNReal.toReal_mono ENNReal.ofReal_ne_top hp)
  rw [ENNReal.toReal_ofReal (exp_pos _).le]
  apply exp_monotone
  rw [neg_div,neg_div,neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (sq_nonneg _)
    (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (mu_nonneg _ _) hu))
    (mul_le_mul_of_nonneg_left h (by norm_num))

theorem window_card (i : ℤ) (d : ℕ) : (window i d).card = 2*d+1 := by
  rw [window,Int.card_Icc]; omega

theorem seed_point_bound (t : ℝ≥0) (k d : ℕ) {p : ℝ}
    (h : ∀ i, arrival i k t ≤ p) :
    (clocks t).real {ω | k ≤ seed 0 ω} ≤ exp (branching 1*t - d) + (2*d+1)*p := by
  let F := {ω : Slice | ∃ B w, Path (ω B) 0 w ∧ d ≤ w.length}
  let G (i : ℤ) := {ω | (point i k).arrived ω}
  have hp : (clocks t).real F ≤ exp (branching 1*t - d) :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((word_bound t 0 d).trans (min_le_right _ _))).trans (ENNReal.toReal_ofReal (exp_pos _).le).le
  have hu : (clocks t).real (⋃ i ∈ window 0 d, G i) ≤ (2*d+1)*p := by
    apply (measureReal_biUnion_finset_le _ _).trans
    simpa [arrival,G,window_card] using
      (Finset.sum_le_sum (s := window 0 d) (fun i _ => h i))
  apply le_trans _ ((measureReal_union_le _ _).trans (add_le_add hp hu))
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [finite_depth t] with ω hd
  intro hk
  obtain ⟨B,w,q,e⟩ := (hd 0).attained
  by_cases he : d ≤ w.length
  · exact Or.inl ⟨B,w,q,he⟩
  have hm : endpoint 0 w ∈ window 0 d :=
    mem_window.mpr (by have := decision_bound 0 w; omega)
  exact Or.inr (Set.mem_iUnion.mpr ⟨_,Set.mem_iUnion.mpr ⟨hm,B,w,q,rfl,le_trans hk e.ge⟩⟩)

theorem too_fast {b : ℝ} (h : 1 < b * shape 0 1) :
    Tendsto (fun t : ℝ≥0 => (clocks t).real {ω | b*t ≤ seed 0 ω}) atTop (𝓝 0) := by
  let δ := b * shape 0 1 - 1
  let c := δ^2 / (4*(1+2*δ))
  have hd : 0 < δ := sub_pos.mpr h
  have hc : 0 < c := by unfold c; positivity
  let A := 2*(branching 1+1)+3
  have ht := NNReal.tendsto_coe_atTop.mpr tendsto_id
  have h1 := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)
  have h2 := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 c hc).comp ht).const_mul A
  have hl := h1.add h2
  simp only [Function.comp_apply,id_eq,rpow_one,mul_zero,add_zero] at hl
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hl
  filter_upwards [eventually_ge_atTop 1] with t hT
  have ht1 : 1 ≤ (t : ℝ) := by exact_mod_cast hT
  have ht0 : 0 < (t : ℝ) := by linarith
  let k := ⌈b*t⌉₊
  let d := ⌈(branching 1+1)*t⌉₊
  have hy (i : ℤ) : arrival i k t ≤ exp (-c * t) := by
    have hu : (t : ℝ) + δ*t ≤ mu i k := by
      have hl := mul_le_mul_of_nonneg_right (Nat.le_ceil (b*t)) vertical_pos.le
      have hm := (shape_min i (Nat.cast_nonneg k)).trans (shape_le_mu i k)
      rw [shape_vertical (Nat.cast_nonneg k)] at hm
      apply le_trans _ (hl.trans hm)
      unfold δ
      exact le_of_eq (by ring)
    apply (point_early t i k (mul_pos hd ht0) hu).trans_eq
    unfold c
    congr 1
    field_simp
  have he : {ω | b*t ≤ seed 0 ω} = {ω | k ≤ seed 0 ω} := by ext; simp [k]
  rw [he]
  apply (seed_point_bound t k d hy).trans
  rw [← mul_assoc]
  refine add_le_add (exp_monotone ?_) (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
  · linarith [show (branching 1+1)*t ≤ (d : ℝ) from Nat.le_ceil _]
  · have hd' : (d : ℝ) < (branching 1+1)*t + 1 :=
      Nat.ceil_lt_add_one (by unfold branching; positivity)
    unfold A
    linarith

theorem speed_eq : speed = 1 / shape 0 1 := by
  refine le_antisymm ?_ ((div_le_iff₀ vertical_pos).mpr ?_)
  · by_contra! h
    obtain ⟨b,hb,hs⟩ := exists_between h
    have hp := (too_fast ((div_lt_iff₀ vertical_pos).mp hb)).add
      (seed_speed_L1.div_const (speed-b))
    rw [zero_div,zero_add] at hp
    suffices (1 : ℝ) ≤ 0 by norm_num at this
    apply ge_of_tendsto hp
    filter_upwards [eventually_gt_atTop 0] with t ht
    have ht' := NNReal.coe_pos.mpr ht
    let F := {ω : Slice | b*t ≤ seed 0 ω}
    let G := {ω : Slice | speed-b ≤ |(seed 0 ω : ℝ)/t-speed|}
    have he : F ∪ G = Set.univ := by
      apply Set.eq_univ_of_forall
      intro ω
      by_cases h : b*t ≤ seed 0 ω
      · exact Or.inl h
      have hn := (div_lt_iff₀ ht').mpr (lt_of_not_ge h)
      exact Or.inr (le_trans (by linarith : speed-b ≤ -((seed 0 ω : ℝ)/t-speed)) (neg_le_abs _))
    have hu := measureReal_union_le (μ := clocks t) F G
    rw [he,probReal_univ] at hu
    apply hu.trans
    apply add_le_add le_rfl
    apply (le_div_iff₀ (sub_pos.mpr hs)).mpr
    rw [mul_comm]
    exact mul_meas_ge_le_integral_of_nonneg (f := fun ω => |(seed 0 ω : ℝ)/t-speed|)
      (Eventually.of_forall fun _ => abs_nonneg _)
      ((((seed_integrable t 0).div_const _).sub (integrable_const _)).abs) _
  · rw [mul_comm]
    exact (div_le_iff₀ speed_pos).mp (shape_lower_y 0 zero_le_one)

theorem vertical_eq {y : ℝ} (hy : 0 ≤ y) : shape 0 y = y / speed := by
  rw [shape_vertical hy,speed_eq,one_div,div_inv_eq_mul]

end
end KPZ
