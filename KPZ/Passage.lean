module

public import KPZ.PoissonWords

@[expose] public section

namespace KPZ

open Filter Topology
noncomputable section
open scoped Classical

structure Target where
  hit : History → Prop
  mono : ∀ {r s}, r.Sublist s → hit r → hit s

namespace Target

variable (P : Target) (B : Box)

def Feasible : Prop := B.Nonempty ∧ ∃ w, (∀ i ∈ w, i ∈ B) ∧ P.hit w

def remaining : ℕ → History → ℝ
  | 0, _ => 0
  | n+1, r => if P.hit r then 0 else
      (1 + ∑ i ∈ B, remaining n (r ++ [i])) / B.card

def cost (r : History) := ⨆ n, P.remaining B n r

theorem remaining_nonneg (n : ℕ) (r : History) : 0 ≤ P.remaining B n r := by
  induction n generalizing r with
  | zero => exact le_rfl
  | succ n ih =>
    rw [remaining]
    split
    · exact le_rfl
    exact div_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => ih _)) (by positivity)

theorem remaining_mono (r : History) : Monotone (fun n => P.remaining B n r) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing r with
  | zero => exact P.remaining_nonneg B 1 r
  | succ n ih =>
    change P.remaining B (n+1) r ≤ P.remaining B (n+2) r
    rw [remaining.eq_2 P B r (n+1),remaining.eq_2 P B r n]
    split
    · exact le_rfl
    exact div_le_div_of_nonneg_right
      (add_le_add le_rfl (Finset.sum_le_sum fun _ _ => ih _)) (by positivity)

theorem remaining_antitone (n : ℕ) {r s : History} (h : r.Sublist s) :
    P.remaining B n s ≤ P.remaining B n r := by
  induction n generalizing r s with
  | zero => exact le_rfl
  | succ n ih =>
    by_cases hs : P.hit s
    · rw [remaining.eq_2 P B s n,ite_eq_left hs]
      exact P.remaining_nonneg _ _ _
    rw [remaining.eq_2 P B s n,ite_eq_right hs,remaining.eq_2 P B r n,ite_eq_right (mt (P.mono h) hs)]
    exact div_le_div_of_nonneg_right
      (add_le_add le_rfl (Finset.sum_le_sum fun _ _ => ih (h.append_right _))) (by positivity)

theorem remaining_le (n : ℕ) (r w : History) (hw : ∀ i ∈ w, i ∈ B) (h : P.hit (r ++ w)) :
    P.remaining B n r ≤ w.length := by
  induction n generalizing r w with
  | zero => rw [remaining]; positivity
  | succ n ih =>
    rw [remaining]
    split
    · positivity
    rename_i hr
    cases w with
    | nil => exact False.elim (hr (by simpa using h))
    | cons i w =>
      have hi := hw i List.mem_cons_self
      have hB : 0 < (B.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨i,hi⟩
      have hu (j : ℤ) : P.remaining B n (r ++ [j]) ≤ (↑(i::w).length : ℝ) :=
        (P.remaining_antitone B _ (List.sublist_append_left _ _)).trans (ih r _ hw h)
      have hstep := ih (r ++ [i]) w (fun j hj => hw j (List.mem_cons_of_mem _ hj))
        (by simpa using h)
      rw [div_le_iff₀ hB,mul_comm,← nsmul_eq_mul,← Finset.sum_const]
      rw [← le_sub_iff_add_le,← Finset.sum_sub_distrib]
      exact le_trans (by simp only [List.length_cons,Nat.cast_succ]; linarith)
        (Finset.single_le_sum (fun j _ => sub_nonneg.mpr (hu j)) hi)

theorem cost_le (r w : History) (hw : ∀ i ∈ w, i ∈ B) (h : P.hit (r ++ w)) :
    P.cost B r ≤ w.length := ciSup_le fun n => P.remaining_le B n r w hw h

theorem cost_hit {r : History} (hr : P.hit r) : P.cost B r = 0 := by
  have h (n : ℕ) : P.remaining B n r = 0 := by
    cases n <;> simp [remaining,hr]
  simp [cost,h]

variable {P B} (h : P.Feasible B)

include h

theorem Feasible.card_pos : 0 < (B.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr h.1

theorem Feasible.bounded (r : History) :
    BddAbove (Set.range fun n => P.remaining B n r) := by
  obtain ⟨w,hw,he⟩ := h.2
  refine ⟨(w.length : ℝ),?_⟩
  rintro _ ⟨n,rfl⟩
  exact P.remaining_le B n r w hw (P.mono (List.sublist_append_right _ _) he)

theorem Feasible.limit (r : History) :
    Tendsto (fun n => P.remaining B n r) atTop (𝓝 (P.cost B r)) :=
  tendsto_atTop_ciSup (P.remaining_mono B r) (h.bounded r)

theorem Feasible.nonneg (r : History) : 0 ≤ P.cost B r :=
  (P.remaining_nonneg B 0 r).trans (le_ciSup (h.bounded r) 0)

theorem Feasible.antitone {r s : History} (hr : r.Sublist s) : P.cost B s ≤ P.cost B r :=
  le_of_tendsto_of_tendsto' (h.limit s) (h.limit r) fun n => P.remaining_antitone B n hr

theorem Feasible.recursion {r : History} (hr : ¬P.hit r) :
    P.cost B r * B.card = 1 + ∑ i ∈ B, P.cost B (r ++ [i]) := by
  have hl := ((h.limit r).comp (tendsto_add_atTop_nat 1)).mul_const (B.card : ℝ)
  have hs := (tendsto_finsetSum B fun i _ => h.limit (r ++ [i])).const_add (1 : ℝ)
  apply tendsto_nhds_unique hl
  apply hs.congr
  intro n
  simp only [Function.comp_apply,remaining.eq_2,ite_eq_right hr,
    div_mul_cancel₀ _ h.card_pos.ne']

def drop (P : Target) (B : Box) (r : History) (i : ℤ) :=
  P.cost B r - P.cost B (r ++ [i])

theorem Feasible.drop_nonneg (r : History) (i : ℤ) : 0 ≤ P.drop B r i :=
  sub_nonneg.mpr (h.antitone (List.sublist_append_left _ _))

omit h in
theorem drop_hit {r : History} (hr : P.hit r) (i : ℤ) : P.drop B r i = 0 := by
  rw [drop,P.cost_hit B hr,P.cost_hit B (P.mono (List.sublist_append_left _ _) hr),sub_self]

theorem Feasible.sum_drop {r : History} (hr : ¬P.hit r) : ∑ i ∈ B, P.drop B r i = 1 := by
  rw [show P.drop B r = fun i => P.cost B r - P.cost B (r ++ [i]) from rfl,
    Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_comm,h.recursion hr,add_sub_cancel_right]

theorem Feasible.drop_le (r : History) {i : ℤ} (hi : i ∈ B) : P.drop B r i ≤ 1 := by
  by_cases hr : P.hit r
  · rw [drop_hit hr]; exact zero_le_one
  exact (Finset.single_le_sum (fun j _ => h.drop_nonneg r j) hi).trans_eq (h.sum_drop hr)

omit h in
theorem cost_le_of_drift (hB : B.Nonempty) (F : History → ℝ)
    (hn : ∀ r, 0 ≤ F r) (hd : ∀ r, ¬ P.hit r → 1 ≤ ∑ i ∈ B, (F r - F (r ++ [i])))
    (r : History) : P.cost B r ≤ F r := by
  apply ciSup_le
  intro n
  induction n generalizing r with
  | zero => exact hn r
  | succ n ih =>
    rw [remaining]
    split
    · exact hn r
    rename_i hr
    have hc : 0 < (B.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hB
    rw [div_le_iff₀ hc]
    have h := hd r hr
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_comm,le_sub_iff_add_le] at h
    exact le_trans (add_le_add le_rfl (Finset.sum_le_sum fun _ _ => ih _)) h

theorem Feasible.cost_mono {C : Box} {Q : Target} (hBC : B ⊆ C)
    (hp : ∀ r, P.hit r → Q.hit r) (r : History) : Q.cost C r ≤ P.cost B r := by
  apply cost_le_of_drift (h.1.mono hBC) _ h.nonneg
  intro s hs
  rw [← h.sum_drop (mt (hp s) hs)]
  exact Finset.sum_le_sum_of_subset_of_nonneg hBC fun i _ _ => h.drop_nonneg s i

end Target
end
end KPZ
