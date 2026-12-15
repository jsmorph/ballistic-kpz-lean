module

public import KPZ.Sharp.Interior

@[expose] public section

namespace KPZ.Sharp

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Panels

def earned (m : ℕ) (z : ℕ → ℝ) (f : ℕ → ℕ → ℝ) (t : ℕ) :=
  if t%(m+1) < m ∧ z (t/(m+1)) ≤ 1 then f (t/(m+1)) t else 0

def penalty (B : ℝ) (d y : ℕ → ℝ) (t : ℕ) := y t + B*bit (d t < y t)

def omitted (L : ℕ) (d y : ℕ → ℝ) :=
  (Finset.range L).filter fun t => d t < y t

variable {m L i j : ℕ} {z d v : ℕ → ℝ} {f : ℕ → ℕ → ℝ} {B D : ℝ}

theorem earned_regular (hi : z i ≤ 1) (hj : j < m) :
    earned m z f (i*(m+1)+j) = f i (i*(m+1)+j) := by
  have he : (i*(m+1)+j)/(m+1) = i := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt (by omega),
      Nat.zero_add]
  rw [earned,he,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt (by omega),ite_eq_left ⟨hj,hi⟩]

theorem earned_last (m i : ℕ) (z : ℕ → ℝ) (f : ℕ → ℕ → ℝ) :
    earned m z f (i*(m+1)+m) = 0 := by
  rw [earned,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt (by omega)]
  simp

theorem earned_bad (hi : 1 < z i) (hj : j < m+1) :
    earned m z f (i*(m+1)+j) = 0 := by
  have he : (i*(m+1)+j)/(m+1) = i := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt hj,
      Nat.zero_add]
  rw [earned,he,ite_eq_right (fun h => hi.not_ge h.2)]

theorem earned_lower (hD : 0 ≤ D) (hz : 0 ≤ z i)
    (hu : v i ≤ ((m:ℝ)+1)*D)
    (h : z i ≤ 1 → v i-2*D ≤ ∑ j ∈ Finset.range m, f i (i*(m+1)+j)) :
    v i-2*D-((m:ℝ)+1)*D*z i ≤ ∑ j ∈ Finset.range (m+1), earned m z f (i*(m+1)+j) := by
  rcases le_or_gt (z i) 1 with hi|hi
  · rw [Finset.sum_range_succ,earned_last,add_zero,
      Finset.sum_congr rfl (fun j hj => earned_regular (f := f) hi (Finset.mem_range.mp hj))]
    exact (sub_le_self _ (by positivity)).trans (h hi)
  rw [Finset.sum_eq_zero (fun j hj => earned_bad hi (Finset.mem_range.mp hj))]
  linarith only [hu,hD,mul_le_mul_of_nonneg_left hi.le (by positivity : 0 ≤ ((m:ℝ)+1)*D)]

theorem earned_upper (hD : 0 ≤ D) (hB : 0 ≤ B) (hz : 0 ≤ z i)
    (h : z i ≤ 1 → ∑ j ∈ Finset.range m, penalty B d (f i) (i*(m+1)+j) ≤ m*D) :
    ∑ j ∈ Finset.range (m+1), penalty B d (earned m z f) (i*(m+1)+j) ≤
      ((m:ℝ)+1)*D+B+((m:ℝ)+1)*B*z i := by
  have ht (t) (he : earned m z f t = 0) : penalty B d (earned m z f) t ≤ B := by
    rw [penalty,he,zero_add]
    exact mul_le_of_le_one_right hB (bit_le _)
  rcases le_or_gt (z i) 1 with hi|hi
  · have he : ∀ j ∈ Finset.range m, penalty B d (earned m z f) (i*(m+1)+j) =
        penalty B d (f i) (i*(m+1)+j) := by
      intro j hj
      rw [penalty,penalty,earned_regular hi (Finset.mem_range.mp hj)]
    rw [Finset.sum_range_succ,Finset.sum_congr rfl he]
    apply (add_le_add (h hi) (ht _ (earned_last _ _ _ _))).trans
    linarith only [hD,show 0 ≤ ((m:ℝ)+1)*B*z i by positivity]
  apply (Finset.sum_le_sum (s := Finset.range (m+1))
    (fun j hj => ht _ (earned_bad hi (Finset.mem_range.mp hj)))).trans
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  linarith only [hB,show 0 ≤ ((m:ℝ)+1)*D by positivity,
    mul_le_mul_of_nonneg_left hi.le (by positivity : 0 ≤ ((m:ℝ)+1)*B)]

theorem grouped_sum (F : ℕ → ℝ) (L r : ℕ) :
    ∑ t ∈ Finset.range (L*r), F t =
      ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range r, F (i*r+j) := by
  induction L with
  | zero => simp
  | succ L ih => rw [Nat.succ_mul,Finset.sum_range_add,ih,Finset.sum_range_succ]

theorem total_penalty (L : ℕ) (B : ℝ) (d y : ℕ → ℝ) :
    ∑ t ∈ Finset.range L, penalty B d y t =
      (∑ t ∈ Finset.range L, y t) + B*(omitted L d y).card := by
  classical
  unfold penalty omitted
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  congr 2
  rw [← Finset.sum_boole]
  exact Finset.sum_congr rfl fun _ _ => by simp [bit]

theorem aggregate (hD : 0 ≤ D) (hDB : D ≤ B)
    (hz : ∀ i, 0 ≤ z i) (hu : ∀ i, v i ≤ ((m:ℝ)+1)*D)
    (h : ∀ i < L, z i ≤ 1 →
      v i-2*D ≤ ∑ j ∈ Finset.range m, f i (i*(m+1)+j) ∧
      ∀ j < m, penalty B d (f i) (i*(m+1)+j) ≤ D) :
    ∃ y : ℕ → ℝ,
      (∀ t ∈ omitted (L*(m+1)) d y, y t ≤ 0) ∧
      (∑ i ∈ Finset.range L, v i) - L*(2*D) - ((m:ℝ)+1)*D*(∑ i ∈ Finset.range L, z i) ≤
        ∑ t ∈ Finset.range (L*(m+1)), y t ∧
      (∑ t ∈ Finset.range (L*(m+1)), y t) + B*(omitted (L*(m+1)) d y).card ≤
        L*(((m:ℝ)+1)*D+B)+((m:ℝ)+1)*B*(∑ i ∈ Finset.range L, z i) := by
  refine ⟨earned m z f,?_,?_,?_⟩
  · intro t ht
    obtain ⟨hl,he⟩ := Finset.mem_filter.mp ht
    rw [Finset.mem_range] at hl
    rw [earned] at he ⊢
    split
    next hu =>
      rw [ite_eq_left hu] at he
      have hi := (Nat.div_lt_iff_lt_mul (Nat.succ_pos m)).mpr hl
      have hh := (h _ hi hu.2).2 _ hu.1
      rw [Nat.div_add_mod',penalty,bit,ite_eq_left he,mul_one] at hh
      exact (le_sub_iff_add_le.mpr hh).trans (sub_nonpos.mpr hDB)
    exact le_rfl
  · have he := Finset.sum_le_sum (s := Finset.range L) fun i hi =>
      earned_lower (f := f) hD (hz i) (hu i) (fun hh => (h i (Finset.mem_range.mp hi) hh).1)
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,
      nsmul_eq_mul,← Finset.mul_sum,← grouped_sum] at he
    exact he
  have he := Finset.sum_le_sum (s := Finset.range L) fun i hi =>
    earned_upper (d := d) (f := f) (m := m) hD (hD.trans hDB) (hz i)
      (fun hh => by
        have ht := Finset.sum_le_sum (s := Finset.range m) fun j hj =>
          (h i (Finset.mem_range.mp hi) hh).2 j (Finset.mem_range.mp hj)
        rwa [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at ht)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul,← Finset.mul_sum,← grouped_sum,total_penalty] at he
  exact he

theorem sum_paid {d y : ℕ → ℝ} (hn : ∀ t ∈ omitted L d y, y t ≤ 0) :
    ∑ t ∈ Finset.range L, y t ≤
      ∑ t ∈ Finset.range L, d t + ∑ t ∈ omitted L d y, max 0 (-d t) := by
  rw [omitted,Finset.sum_filter,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  split
  next hu => linarith only [le_max_right (0:ℝ) (-d i),hn i (Finset.mem_filter.mpr ⟨hi,hu⟩)]
  next hu => rw [add_zero]; exact le_of_not_gt hu

end
end KPZ.Sharp
