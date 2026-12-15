module

public import KPZ.Barrier.StripTail

@[expose] public section

namespace KPZ.Barrier

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real

theorem polynomial_decay {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (C : ℝ) (k M : ℕ) :
    ∀ᶠ n : ℕ in atTop, C*(n:ℝ)^k * exp (-d*(n:ℝ)^a) ≤ 1/(n:ℝ)^M := by
  have h := (((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(k+M:ℕ)/a) d hd).comp
    (tendsto_rpow_atTop ha)).comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul C
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one),eventually_gt_atTop 0] with n hn hn₀
  change C*(((n:ℝ)^a)^(↑(k+M:ℕ)/a) * exp (-d*(n:ℝ)^a)) < 1 at hn
  rw [← rpow_mul (by positivity),mul_div_cancel₀ _ ha.ne',rpow_natCast,pow_add] at hn
  rw [le_div_iff₀ (by positivity)]
  linarith only [hn]

theorem scale_floor {a : ℝ} (ha : 0 < a) {P : ℕ → Prop} (hp : ∀ᶠ m in atTop, P m) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℝ, (n:ℝ)^a ≤ r →
      P ⌊r/100⌋₊ ∧ (n:ℝ)^(a*0.99) ≤ (⌊r/100⌋₊:ℝ) ∧
        (⌊r/100⌋₊:ℝ)*100 ≤ r ∧ r ≤ 500000*(⌊r/100⌋₊:ℝ) := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 hp
  have hh := ((tendsto_rpow_atTop (show 0 < a*0.99 by positivity)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (max 200 (m:ℝ))
  have ht := ((tendsto_rpow_atTop (show 0 < a*0.01 by positivity)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 200
  filter_upwards [hh,ht] with n hn ht r hr
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hn
  change 200 ≤ (n:ℝ)^(a*0.99) at h₁
  change 200 ≤ (n:ℝ)^(a*0.01) at ht
  have h₃ := mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (n:ℝ)^(a*0.99))
  rw [← rpow_add_of_nonneg (by positivity) (by positivity) (by positivity),
    show a*0.01+a*0.99 = a by ring] at h₃
  have h₄ := Nat.lt_floor_add_one (r/100)
  have h₅ : (n:ℝ)^(a*0.99) ≤ (⌊r/100⌋₊:ℝ) := by linarith
  refine ⟨hm _ (Nat.cast_le.mp (h₂.trans h₅)),h₅,?_,by linarith⟩
  linarith only [Nat.floor_le (by linarith : 0 ≤ r/100)]

theorem geometric_round {q t : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (ht : 1 ≤ t) :
    q^⌊t⌋₊ ≤ exp (-((1-q)/2)*t) := by
  have hk : 1 ≤ (⌊t⌋₊:ℝ) := by exact_mod_cast (Nat.le_floor (by simpa : ((1:ℕ):ℝ) ≤ t))
  have h₀ := (show q ≤ exp (q-1) by linarith only [add_one_le_exp (q-1)])
  apply (pow_le_pow_left₀ hq h₀ _).trans
  rw [← exp_nat_mul,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right
    (show t ≤ 2*(⌊t⌋₊:ℝ) by linarith [Nat.lt_floor_add_one t])
    (sub_nonneg.mpr hq'.le)]

theorem stretched_decay {a b d : ℝ} (ha : 0 < a) (hb : b < a) (hd : 0 < d)
    (C : ℝ) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, C*(n:ℝ)^k * exp (-d*(n:ℝ)^a) ≤ exp (-((n:ℝ)^b)) := by
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hb)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [polynomial_decay ha (half_pos hd) C k 0,ht.eventually_ge_atTop (2/d),
    eventually_gt_atTop 0] with n h he hn
  have hp : 0 < (n:ℝ) := by positivity
  change 2/d ≤ (n:ℝ)^(a-b) at he
  rw [Real.rpow_sub hp,div_le_div_iff₀ hd (by positivity)] at he
  rw [pow_zero,div_one] at h
  rw [show -d*(n:ℝ)^a = -(d/2)*(n:ℝ)^a + -(d/2)*(n:ℝ)^a by ring,
    exp_add,← mul_assoc]
  exact (mul_le_of_le_one_left (exp_pos _).le h).trans
    (exp_le_exp.mpr (by linarith only [he]))

def barrierError (a : ℝ) (n : ℕ) := exp (-((n:ℝ)^(a*0.235)))

theorem barrierError_small {a : ℝ} (ha : 0 < a) (M : ℕ) :
    ∀ᶠ n : ℕ in atTop, barrierError a n ≤ 1/(n:ℝ)^M := by
  simpa [barrierError] using polynomial_decay (show 0 < a*0.235 by positivity)
    zero_lt_one 1 0 M

theorem stripError_stretched {a q : ℝ} (ha : 0 < a) (hq : q < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (n:ℝ)^(a*0.99) ≤ m → ∀ D : Box, D.card ≤ n^4 →
      stripError n m D ≤ 1-q ∧
      stripError n m D / (1-q) + stripError n m D ≤ 2*barrierError a n := by
  let B := max (1/(1-q)) 1
  have hB := le_max_right (1/(1-q)) 1
  have hB' := le_max_left (1/(1-q)) 1
  have h₀ : 0 < B := zero_lt_one.trans_le hB
  have hp : 0 ≤ panelConstant := zero_le_one.trans panelConstant_ge
  have he := stretched_decay (by positivity : 0 < a*0.2376)
    (show a*0.235 < a*0.2376 by linarith) zero_lt_one
    (B*(4*panelConstant)) 6
  filter_upwards [he,eventually_ge_atTop 1] with n hn hn₀ m hm D hD
  have hn₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hn₀
  have hm' : (n:ℝ)^(a*0.2376) ≤ (m:ℝ)^(0.24:ℝ) := by
    rw [show a*0.2376=a*0.99*(0.24) by ring,rpow_mul (by positivity)]
    exact rpow_le_rpow (by positivity) hm (by norm_num)
  have hD' : (D.card:ℝ) ≤ (n:ℝ)^4 := by exact_mod_cast hD
  have hD'' : ((n:ℝ)+1)^2 * D.card ≤ 4*(n:ℝ)^6 := by
    apply (mul_le_mul (pow_le_pow_left₀ (by positivity)
      (show (n:ℝ)+1 ≤ 2*n by linarith) 2) hD' (by positivity) (by positivity)).trans
    exact le_of_eq (by ring)
  have hh : B*stripError n m D ≤ barrierError a n := by
    apply le_trans _ hn
    unfold stripError exception
    rw [neg_one_mul]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul hD''
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hm')) hp)
      (by positivity) (by positivity)) h₀.le).trans ?_
    exact le_of_eq (by ring)
  have hd : 0 ≤ stripError n m D := by
    unfold stripError; exact mul_nonneg (by positivity) (exception_nonneg _)
  have h₁ : stripError n m D/(1-q) ≤ barrierError a n := by
    rw [div_eq_mul_one_div,mul_comm]
    exact (mul_le_mul_of_nonneg_right hB' hd).trans hh
  have h₂ := (le_mul_of_one_le_left hd hB).trans hh
  refine ⟨?_,by rw [two_mul];exact add_le_add h₁ h₂⟩
  have h₃ := h₁.trans (show barrierError a n ≤ 1 from
    exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  rw [div_le_iff₀ (sub_pos.mpr hq),one_mul] at h₃
  exact h₃

theorem tail_stretched {a q : ℝ} (ha : 0 < a) (hq : 0 ≤ q) (hq' : q < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (n:ℝ)^(a*0.99) ≤ m → ∀ u : ℝ, 1 ≤ u →
      q^⌊min u ((m:ℝ)^(0.24:ℝ))⌋₊ ≤ exp (-((1-q)/2)*u) + barrierError a n := by
  have he := stretched_decay (by positivity : 0 < a*0.2376)
    (show a*0.235 < a*0.2376 by linarith) (half_pos (sub_pos.mpr hq')) 1 0
  filter_upwards [he,eventually_ge_atTop 1] with n hn hn₀ m hm u hu
  have hn₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hn₀
  have hm' : (n:ℝ)^(a*0.2376) ≤ (m:ℝ)^(0.24:ℝ) := by
    rw [show a*0.2376=a*0.99*(0.24) by ring,rpow_mul (by positivity)]
    exact rpow_le_rpow (by positivity) hm (by norm_num)
  rcases le_total u ((m:ℝ)^(0.24:ℝ)) with ht|ht
  · rw [min_eq_left ht]
    exact (geometric_round hq hq' hu).trans (le_add_of_nonneg_right (exp_pos _).le)
  rw [min_eq_right ht]
  rw [pow_zero,mul_one,one_mul] at hn
  apply le_trans _ (le_add_of_nonneg_left (exp_pos _).le)
  refine (geometric_round hq hq' ((one_le_rpow hn₁ (by positivity)).trans hm')).trans ?_
  apply le_trans _ hn
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left hm' (neg_nonpos.mpr
    (half_pos (sub_pos.mpr hq')).le))

theorem stripError_small {a q : ℝ} (ha : 0 < a) (hq : q < 1) (M : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (n:ℝ)^(a*0.99) ≤ m → ∀ D : Box, D.card ≤ n^4 →
      stripError n m D ≤ 1-q ∧
      stripError n m D / (1-q) + stripError n m D ≤ 2/(n:ℝ)^M := by
  filter_upwards [stripError_stretched ha hq,barrierError_small ha M] with n hn he m hm D hD
  obtain ⟨h,h'⟩ := hn m hm D hD
  exact ⟨h,h'.trans (by rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left he zero_le_two)⟩

theorem tail_round {a q : ℝ} (ha : 0 < a) (hq : 0 ≤ q) (hq' : q < 1) (M : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (n:ℝ)^(a*0.99) ≤ m → ∀ u : ℝ, 1 ≤ u →
      q^⌊min u ((m:ℝ)^(0.24:ℝ))⌋₊ ≤ exp (-((1-q)/2)*u) + 1/(n:ℝ)^M := by
  filter_upwards [tail_stretched ha hq hq',barrierError_small ha M] with n hn he m hm u hu
  exact (hn m hm u hu).trans (add_le_add le_rfl he)

end
end KPZ.Barrier
