module

public import KPZ.PassageTail
public import KPZ.WordBound

@[expose] public section

namespace KPZ

open Real
open scoped Classical
noncomputable section

def mark (p : Prop) := if p then (1 : ℝ) else 0

def chance (B : Box) (n : ℕ) (E : History → Prop) :=
  (∑ w ∈ words B n, mark (E w)) / (B.card : ℝ)^n

theorem mark_nonneg (p : Prop) : 0 ≤ mark p := by unfold mark; split <;> norm_num

theorem mark_le {p : Prop} {x : ℝ} (hx : 0 ≤ x) (hp : p → 1 ≤ x) : mark p ≤ x := by
  unfold mark
  split
  · exact hp ‹p›
  exact hx

variable {B : Box} {n : ℕ}

theorem chance_mono {E F : History → Prop} (h : ∀ w ∈ words B n, E w → F w) :
    chance B n E ≤ chance B n F := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Finset.sum_le_sum fun w hw => mark_le (mark_nonneg _) fun he => by simp [mark,h w hw he]

theorem chance_union (B : Box) (n : ℕ) (E F : History → Prop) :
    chance B n (fun r => E r ∨ F r) ≤ chance B n E + chance B n F := by
  unfold chance
  rw [← add_div,← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine Finset.sum_le_sum fun r _ => ?_
  by_cases h : E r <;> by_cases g : F r <;> norm_num [mark,h,g]

theorem chance_exists {ι : Type*} (I : Finset ι) (E : ι → History → Prop) {p : ℝ}
    (h : ∀ i ∈ I, chance B n (E i) ≤ p) :
    chance B n (fun r => ∃ i ∈ I, E i r) ≤ I.card * p := by
  apply le_trans _ (show ∑ i ∈ I, chance B n (E i) ≤ I.card * p by
    simpa using (Finset.sum_le_sum h))
  unfold chance
  rw [← Finset.sum_div,Finset.sum_comm (s := I)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine Finset.sum_le_sum fun r _ =>
    mark_le (Finset.sum_nonneg fun i _ => mark_nonneg _) ?_
  rintro ⟨i,hi,he⟩
  exact (show 1 ≤ mark (E i r) by simp [mark,he]).trans
    (Finset.single_le_sum (fun j _ => mark_nonneg (E j r)) hi)

theorem exists_good (hB : B.Nonempty) {E : History → Prop} (h : chance B n E < 1) :
    ∃ w ∈ words B n, ¬E w := by
  by_contra! hn
  have hp : 0 < (B.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hB
  have he : ∑ w ∈ words B n, mark (E w) = (B.card : ℝ)^n := by
    calc
      _ = ∑ _ ∈ words B n, (1 : ℝ) := Finset.sum_congr rfl fun w hw => by simp [mark,hn w hw]
      _ = _ := by simp
  rw [chance,he,div_self (by positivity)] at h
  exact lt_irrefl _ h

def segment (a b : ℕ) (r : History) := (r.drop a).take b

theorem chance_segment (hB : B.Nonempty) {a b : ℕ} (h : a + b ≤ n) (E : History → Prop) :
    chance B n (fun r => E (segment a b r)) = chance B b E := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
  have hp : 0 < (B.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hB
  have he : ∑ w ∈ words B (a+b+c), mark (E (segment a b w)) =
      (B.card : ℝ)^a * ((B.card : ℝ)^c * ∑ w ∈ words B b, mark (E w)) := by
    rw [Nat.add_assoc,words_sum_add]
    conv_rhs =>
      rw [← Nat.cast_pow,← card_words,← nsmul_eq_mul,← Finset.sum_const]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [words_sum_add,Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    have ha := (mem_words.mp hu).1
    have hb := (mem_words.mp hv).1
    simp only [segment,← ha,List.drop_left,← hb,List.take_left,Finset.sum_const,nsmul_eq_mul,
      card_words,Nat.cast_pow]
  rw [chance,he,chance,pow_add,pow_add]
  field_simp

theorem chance_exp (hB : B.Nonempty) (m : ℕ) (E : History → Prop)
    {a u : ℝ} (hu : 0 ≤ (B.card : ℝ) + u)
    (h : ∑ w ∈ words B (m*B.card), mark (E w) ≤ (B.card + u)^(m*B.card) * exp a) :
    chance B (m*B.card) E ≤ exp (u*m+a) := by
  have hp : 0 < (B.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hB
  have he : (B.card + u) / B.card ≤ exp (u / B.card) := by
    rw [add_div,div_self hp.ne',add_comm]
    exact add_one_le_exp _
  apply (div_le_div_of_nonneg_right h (by positivity : 0 ≤ (B.card : ℝ)^(m*B.card))).trans
  rw [mul_div_right_comm,← div_pow,exp_add]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  apply (pow_le_pow_left₀ (div_nonneg hu hp.le) he _).trans_eq
  rw [← exp_nat_mul,Nat.cast_mul]
  congr 1
  field_simp

theorem chance_depth (hB : B.Nonempty) (m d : ℕ) :
    chance B (m*B.card) (fun r => d < depth r 0) ≤ exp (branching 1*m - d) := by
  rw [sub_eq_add_neg]
  refine chance_exp hB _ _ (by unfold branching; positivity) ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right (depth_sum_bound B _ 0 1) (exp_pos _).le)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun r _ => mark_le (by positivity) ?_
  intro h
  rw [← exp_add,one_le_exp_iff,one_mul]
  exact sub_nonneg.mpr (Nat.cast_le.mpr h.le)

namespace Target

variable {P : Target}

theorem Feasible.chance (h : P.Feasible B) (m : ℕ) (z : ℝ) (E : History → Prop)
    (hs : ∀ r, E r → 1 ≤ P.potential B z r) :
    KPZ.chance B (m*B.card) E ≤ exp ((exp z - 1)*m - z * P.cost B []) := by
  have hc : (1 : ℝ) ≤ B.card := by exact_mod_cast Finset.card_pos.mpr h.1
  have hv : 0 ≤ B.card + (exp z - 1) := by linarith [exp_pos z]
  rw [sub_eq_add_neg,← neg_mul]
  apply chance_exp h.1 m E hv
  have hl := words_sum_growth hv (h.potential_step z) (m*B.card) []
  simp only [List.nil_append] at hl
  exact (Finset.sum_le_sum fun r _ => mark_le (P.potential_nonneg _ _ r) (hs r)).trans
    (hl.trans (mul_le_mul_of_nonneg_left (P.potential_le _ _ _) (pow_nonneg hv _)))

theorem Feasible.chance_early (h : P.Feasible B) (m : ℕ) {a u : ℝ} (hu : 0 < u)
    (hm : m + u ≤ a) (ha : a ≤ P.cost B []) :
    KPZ.chance B (m*B.card) P.hit ≤ exp (-(u^2) / (4*(a+u))) := by
  obtain ⟨z,hz,he⟩ := early_exponent (Nat.cast_nonneg _) hu hm
  refine (h.chance m z _ (fun r hr => ?_)).trans (exp_monotone
    ((sub_le_sub le_rfl (mul_le_mul_of_nonneg_left ha hz)).trans he))
  simp [potential,not_lt.mpr hz,P.cost_hit B hr]

theorem Feasible.chance_late (h : P.Feasible B) (m : ℕ) {a u : ℝ} (hu : 0 < u)
    (hm : a + u ≤ m) (ha : P.cost B [] ≤ a) :
    KPZ.chance B (m*B.card) (fun r => ¬P.hit r) ≤ exp (-(u^2) / (4*(a+u))) := by
  obtain ⟨z,hz,he⟩ := late_exponent ((h.nonneg _).trans ha) hu hm
  refine (h.chance m z _ (fun r hr => ?_)).trans (exp_monotone
    ((sub_le_sub le_rfl (mul_le_mul_of_nonpos_left ha hz)).trans he))
  rw [potential,ite_eq_right (by simp [hr])]
  exact one_le_exp (mul_nonneg (neg_nonneg.mpr hz) (h.nonneg _))

end Target

end
end KPZ
