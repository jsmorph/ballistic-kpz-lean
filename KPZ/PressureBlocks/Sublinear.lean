module

public import KPZ.PressureBlocks.ReturnNorm

@[expose] public section

namespace KPZ.PressureBlocks

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real

namespace Dyad

variable {α : ℝ} {i : ℕ}

theorem away_drop (hα : α ≤ 1/2) (h : ¬ Near α i) :
    price α (i+1) ≤ 3/4*price α i := by
  have ha := amplitude_pos α i
  have hh : amplitude α (i+1) ≤ 3/2*amplitude α i := by
    rw [amplitude]
    apply max_le
    · apply mul_le_mul_of_nonneg_right _ ha.le
      apply (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hα).trans
      rw [← sqrt_eq_rpow]
      exact (sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
    rw [pow_succ']
    apply (beta_doubling (by positivity)).trans
    unfold Near at h
    linarith
  rw [price,price,pow_succ',← mul_div_assoc,← div_div]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

namespace Setup

theorem deficit_decreasing (J i : ℕ) : deficit J (i+1) ≤ deficit J i := by
  have h := expected_drop (2^(i+J)) (le_refl (0:ℝ))
  have he (ω) : min (positive (2^(i+J)) ω) 0 = 0 := min_eq_right (positive_nn _ _)
  simp only [clipped,he,integral_zero,mul_zero,sub_zero] at h
  rw [← two_mul,← pow_succ',show i+J+1=i+1+J by omega] at h
  rw [deficit,deficit,pow_succ' (2:ℝ) i,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (2:ℝ)^i)]

theorem combined_drop (A : Setup α) :
    ∃ (f : ℕ → ℝ) (M r : ℝ), 1 ≤ M ∧ 0 < r ∧ r < 1 ∧
      ∀ᶠ i : ℕ in atTop, price α i ≤ f i ∧ f i ≤ M*price α i ∧ f (i+1) ≤ r*f i := by
  obtain ⟨J,M,c,hM,hc,h⟩ := A.deficit_drop
  let d := min c (1/4)
  have hd : 0 < d := lt_min hc (by norm_num)
  have hd' : d ≤ 1/4 := min_le_right _ _
  let f := fun i => price α i + deficit J i
  refine ⟨f,1+M,1-d/(1+M),by linarith,?_,?_,?_⟩
  · exact sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
  · exact sub_lt_self _ (by positivity)
  filter_upwards [h] with i h
  have hp := price_pos α i
  have he : f i ≤ (1+M)*price α i := by unfold f; linarith [h.1]
  refine ⟨le_add_of_nonneg_right (deficit_nn _ _),he,?_⟩
  have hf : d/(1+M)*f i ≤ d*price α i := by
    apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ d/(1+M))).trans
    rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  rw [sub_mul,one_mul]
  apply le_trans _ (sub_le_sub_left hf _)
  unfold f
  by_cases hi : Near α i
  · have hm := price_anti (A.half.trans (by norm_num : (1:ℝ)/2 ≤ 1)) (Nat.le_succ i)
    linarith only [h.2 hi,hm,mul_le_mul_of_nonneg_right (show d ≤ c from min_le_left _ _) hp.le]
  linarith only [deficit_decreasing J i,away_drop A.half hi,mul_le_mul_of_nonneg_right hd' hp.le]

theorem price_decay (A : Setup α) :
    ∃ M r : ℝ, 1 ≤ M ∧ 0 < r ∧ r < 1 ∧ ∀ᶠ i : ℕ in atTop,
      ∀ n : ℕ, price α (i+n) ≤ M*r^n*price α i := by
  obtain ⟨f,M,r,hM,hr,hr',h⟩ := A.combined_drop
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  refine ⟨M,r,hM,hr,hr',?_⟩
  filter_upwards [eventually_ge_atTop N] with i hi n
  apply (hN (i+n) (by omega)).1.trans
  induction n with
  | zero => simpa using (hN i hi).2.1
  | succ n ih =>
    apply ((hN (i+n) (by omega)).2.2).trans
    apply (mul_le_mul_of_nonneg_left ih hr.le).trans
    rw [pow_succ]
    exact le_of_eq (by ring)


theorem global_decay (A : Setup α) :
    ∃ M r : ℝ, 1 ≤ M ∧ 0 < r ∧ r < 1 ∧
      ∀ i n : ℕ, price α (i+n) ≤ M*r^n*price α i := by
  obtain ⟨M,r,hM,hr,hr',h⟩ := A.price_decay
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  have h₀ := zero_lt_one.trans_le hM
  have ha := price_anti (A.half.trans (by norm_num : (1:ℝ)/2 ≤ 1))
  have he : 1 ≤ M/r^N := (one_le_div (by positivity)).mpr
    ((pow_le_one₀ hr.le hr'.le).trans hM)
  refine ⟨M/r^N,r,he,hr,hr',?_⟩
  intro i n
  rcases le_total n N with hn|hn
  · apply (ha (Nat.le_add_right i n)).trans
    apply le_mul_of_one_le_left (price_pos _ _).le
    apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr'.le hn)
      (by positivity : 0 ≤ M/r^N))
    rwa [div_mul_cancel₀ _ (by positivity)]
  have hh := hN (i+N) (by omega) (n-N)
  rw [Nat.add_assoc,Nat.add_sub_of_le hn] at hh
  apply hh.trans
  rw [show M/r^N*r^n = M*r^(n-N) by
    rw [div_mul_eq_mul_div,pow_sub₀ _ hr.ne' hn,mul_div_assoc,div_eq_mul_inv]]
  exact mul_le_mul_of_nonneg_left (ha (Nat.le_add_right _ _)) (by positivity)

theorem price_small (A : Setup α) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ i : ℕ, price α (i+n) ≤ δ*price α i := by
  obtain ⟨M,r,_,hr,hr',h⟩ := A.global_decay
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').const_mul M
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with n hn i
  exact (h i n).trans (mul_le_mul_of_nonneg_right hn.le (price_pos _ _).le)

theorem sublinear (A : Setup α) :
    ∃ C δ : ℝ, 1 ≤ C ∧ 0 < δ ∧ ∀ i n : ℕ,
      amplitude α (i+n) ≤ C*((2:ℝ)^n)^(1-δ)*amplitude α i := by
  obtain ⟨M,r,hM,hr,hr',h⟩ := A.global_decay
  let δ := -log r/log 2
  have h₂ := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hδ := div_pos (neg_pos.mpr (Real.log_neg hr hr')) h₂
  refine ⟨M,δ,hM,hδ,?_⟩
  intro i n
  have he : ((2:ℝ)^n)^(1-δ) = 2^n*r^n := by
    rw [← rpow_natCast_mul (by norm_num),mul_comm (n:ℝ),rpow_mul_natCast (by norm_num),
      ← mul_pow]
    have hh : (2:ℝ)^(1-δ) = 2*r := by
      rw [rpow_def_of_pos (by norm_num),show log 2*(1-δ) = log 2+log r
        by unfold δ; field_simp; ring,exp_add,exp_log (by norm_num),exp_log hr]
    rw [hh]
  rw [he]
  have hp := h i n
  rw [price,price,pow_add,← div_div,← mul_div_assoc] at hp
  have ht := (div_le_div_iff₀ (by positivity) (by positivity)).mp hp
  rw [div_mul_cancel₀ _ (by positivity)] at ht
  linarith only [ht]

end Setup

theorem envelope_sublinear (hl : 0 < loss (1/4)) (hα : 0 < α) (hα' : α ≤ 1/2) :
    ∃ C δ : ℝ, 1 ≤ C ∧ 0 < δ ∧ ∀ i n : ℕ,
      amplitude α (i+n) ≤ C*((2:ℝ)^n)^(1-δ)*amplitude α i :=
  (setup hl hα hα').elim Setup.sublinear

theorem saving_at_contact (hl : 0 < loss (1/4)) (hα : 0 < α) (hα' : α ≤ 1/2) :
    ∃ (J : ℕ) (p : ℝ), 0 < p ∧ ∀ᶠ i : ℕ in atTop, Near α i →
      p ≤ (clocks (duration (i+J):ℕ)).real
        (offer (duration (i+J):ℕ) 0 0 (-amplitude α i)) :=
  (setup hl hα hα').elim Setup.return_saving

end Dyad

end
end KPZ.PressureBlocks
