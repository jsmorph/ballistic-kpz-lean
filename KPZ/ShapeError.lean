module

public import KPZ.Window

@[expose] public section

namespace KPZ

open Real Filter
noncomputable section

def radius (x : ℤ) (k : ℕ) := 1 + x.natAbs + k

def shapeError (r : ℝ) := √(r * log (2*r))

theorem radius_pos (x : ℤ) (k : ℕ) : 0 < radius x k := by unfold radius; omega

theorem shapeError_pos {r : ℝ} (h : 1 ≤ r) : 0 < shapeError r :=
  sqrt_pos.mpr (mul_pos (by linarith) (log_pos (by linarith)))

theorem shapeError_mono {r s : ℝ} (hr : 1 ≤ r) (hs : r ≤ s) :
    shapeError r ≤ shapeError s := by
  apply sqrt_le_sqrt
  exact mul_le_mul hs (log_le_log (by linarith) (by linarith))
    (log_nonneg (by linarith)) (by linarith)

theorem shapeError_one_le {r : ℝ} (hr : 1 ≤ r) : 1 ≤ 2 * shapeError r := by
  have hl := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  have hs := sq_sqrt (show 0 ≤ 1 * log (2*1) by norm_num; exact log_nonneg (by norm_num))
  have hn := (shapeError_pos hr).le
  have hm := shapeError_mono (le_refl 1) hr
  unfold shapeError at *
  norm_num at hs hl hm
  nlinarith [sqrt_nonneg (log 2)]

theorem shapeError_double {r : ℝ} (hr : 2 ≤ r) :
    shapeError (2*r) ≤ (7/4) * shapeError r := by
  have hx : 0 < r := by linarith
  have hh := log_le_log (by positivity : (0 : ℝ) < 2*2) (by linarith : 2*2 ≤ 2*r)
  rw [log_mul (by norm_num) (by norm_num)] at hh
  refine sqrt_le_iff.mpr ⟨mul_nonneg (by norm_num) (shapeError_pos (by linarith)).le,?_⟩
  rw [mul_pow,shapeError,sq_sqrt (mul_nonneg hx.le (log_nonneg (by linarith))),
    log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hh hx.le,
    mul_nonneg hx.le (log_nonneg (by linarith : 1 ≤ 2*r))]

theorem chance_error {r a : ℝ} (hr : 1 ≤ r) (hH : 256 * shapeError r ≤ r)
    (ha : 0 ≤ a) (hu : a ≤ 200*r) :
    exp (-((256*shapeError r)^2) / (4*(a+256*shapeError r))) ≤ (1/4) / (2*r)^40 := by
  have hx := shapeError_pos hr
  have hlog := log_nonneg (by linarith : 1 ≤ 2*r)
  have h : 0 < r := by linarith
  calc
    _ ≤ exp (-((42 : ℕ) * log (2*r))) := by
      apply exp_monotone
      rw [neg_div,neg_le_neg_iff,le_div_iff₀ (by positivity),mul_pow,shapeError,
        sq_sqrt (mul_nonneg h.le hlog)]
      push_cast
      have he := mul_le_mul_of_nonneg_right (by linarith :
        42*(4*(a+256*shapeError r)) ≤ 65536*r) hlog
      unfold shapeError at he
      linarith
    _ ≤ _ := by
      rw [exp_neg,exp_nat_mul,exp_log (by positivity),show 42 = 2 + 40 by rfl,
        pow_add,← one_div,div_div]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity)
        (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity))

theorem depth_error {r T : ℕ} (hr : 1 ≤ r) (ht : T ≤ 4*r) :
    exp (branching 1 * T - (↑(100*r) : ℝ)) ≤ 1/4 := by
  have he : exp 1 ≤ 3 := by
    have h := exp_bound' zero_le_one (le_refl 1) (show 0 < 2 by decide)
    norm_num [Finset.sum_range_succ,Nat.factorial] at h
    linarith
  have ht' : (T : ℝ) ≤ 4*r := by exact_mod_cast ht
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hh : branching 1 * T - (↑(100*r) : ℝ) ≤ -3 := by
    unfold branching
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg T : 0 ≤ (T : ℝ))]
  apply (exp_monotone hh).trans
  rw [exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 3])

theorem test_count {r T : ℕ} (hr : 1 ≤ r) (ht : T ≤ 4*r) :
    ((tests T (100*r)).card : ℝ) ≤ (2*(r : ℝ))^40 := by
  have hp : r ≤ r^8 := le_self_pow₀ hr (by decide)
  let q := (2*r)^8
  have hq : 256*r ≤ q := by
    unfold q
    rw [mul_pow]
    exact Nat.mul_le_mul_left 256 hp
  suffices he : (tests T (100*r)).card ≤ (2*r)^40 by exact_mod_cast he
  apply (card_tests _ _).trans
  rw [show (2*r)^40 = q*(q*(q*(q*q))) by unfold q; ring]
  gcongr <;> omega

theorem exists_passing {r T : ℕ} (hr : 1 ≤ r) (ht : T ≤ 4*r)
    (hH : 256*shapeError r ≤ r) {P : Target} {B : Box} (hB : P.Feasible B)
    (hT : P.cost B [] + 256*shapeError r ≤ T)
    (hf : ∀ p ∈ tests T (100*r), (testTarget p).Feasible B) :
    ∃ w, w.length = T*B.card ∧ P.hit w ∧ depth w 0 ≤ 100*r ∧
      passes B.card T (100*r) (256*shapeError r) w := by
  let H := 256*shapeError r
  let D := 100*r
  let n := T * B.card
  let E (w : History) := ¬ P.hit w
  let F (w : History) := D < depth w 0
  let G (w : History) := ∃ p ∈ tests T D, fails B.card H p w
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have ht' : (T : ℝ) ≤ 4*r := by exact_mod_cast ht
  have hh : 0 < H := mul_pos (by norm_num) (shapeError_pos hr')
  have hp : 1 ≤ (2*(r : ℝ))^40 := one_le_pow₀ (by linarith)
  have ha : chance B n E ≤ 1/4 := by
    apply (hB.chance_late T hh hT le_rfl).trans
    apply (chance_error hr' hH (hB.nonneg _) (by unfold H at hh; linarith)).trans
    exact div_le_self (by norm_num) hp
  have hb : chance B n F ≤ 1/4 := (chance_depth hB.1 _ _).trans (depth_error hr ht)
  have hc : chance B n G ≤ 1/4 := by
    apply (chance_exists _ _ (fun p h => chance_fails hh p h (hf p h))).trans
    have hmk := chance_error hr' hH (show 0 ≤ 2*(D : ℝ) by positivity) (by unfold D; push_cast; linarith)
    apply (mul_le_mul (test_count hr ht) hmk (exp_pos _).le (by positivity)).trans_eq
    exact mul_div_cancel₀ _ (zero_lt_one.trans_le hp).ne'
  have h : chance B n (fun r => E r ∨ F r ∨ G r) < 1 := by
    apply lt_of_le_of_lt (chance_union _ _ _ _)
    linarith [chance_union B n F G]
  obtain ⟨w,hw,he⟩ := exists_good hB.1 h
  unfold E F G at he
  push Not at he
  exact ⟨w,(mem_words.mp hw).1,he.1,he.2.1,he.2.2⟩

theorem mu_double (x : ℤ) (k : ℕ) :
    mu x k ≤ mu (2*x) (2*k) / 2 + 520 * shapeError (radius x k) := by
  let r := radius x k
  have hr : 1 ≤ r := radius_pos x k
  have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have he : (r : ℝ) = 1 + (x.natAbs : ℝ) + k := by unfold r radius; push_cast; rfl
  let H := 256 * shapeError r
  have hh : 0 < H := mul_pos (by norm_num) (shapeError_pos hr')
  change mu x k ≤ mu (2*x) (2*k) / 2 + 520*shapeError r
  by_cases hH : H ≤ r
  · let T := ⌈mu (2*x) (2*k) + 1 + H⌉₊
    have hu : mu (2*x) (2*k) ≤ 2*(r : ℝ)-2 := by
      apply (mu_upper _ _).trans
      rw [Int.natAbs_mul,show (2 : ℤ).natAbs = 2 by rfl]
      push_cast
      linarith
    have hc : (T : ℝ) < mu (2*x) (2*k) + 1 + H + 1 :=
      Nat.ceil_lt_add_one (by linarith [mu_nonneg (2*x) (2*k)])
    have ht : T ≤ 4*r := by
      have : (T : ℝ) ≤ 4*r := by linarith
      exact_mod_cast this
    have hp := point_reachable (2*x) (2*k)
    have hl := hp.cost_limit.eventually
      (gt_mem_nhds (show (point (2*x) (2*k)).meanTime < mu (2*x) (2*k) + 1 from
        lt_add_one _))
    obtain ⟨B,⟨hf,hB⟩,hcost⟩ := (((tests_feasible T (100*r)).and hp.eventually).and hl).exists
    have hT : (point (2*x) (2*k)).cost B [] + H ≤ T :=
      le_trans (add_le_add hcost.le le_rfl) (Nat.le_ceil _)
    obtain ⟨w,hw,hit,hd,h⟩ := exists_passing hr ht hH hB hT hf
    have hdbl := h.half (Finset.card_pos.mpr hB.1) hw hd hit
    unfold H at hc
    linarith [shapeError_one_le hr']
  · unfold H at hH
    linarith [mu_upper x k,mu_nonneg (2*x) (2*k)]

end
end KPZ
