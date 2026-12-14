module

public import KPZ.Penalty.Basic

@[expose] public section

namespace KPZ.Penalty

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

variable {n m Λ : ℕ} {x y : ℤ}

theorem dest_zero (a : Move) (x : ℤ) : a.dest x = x + a.dest 0 := by
  cases a <;> simp [Move.dest,sub_eq_add_neg]

theorem offset_append (u : Word m) (w : Word n) : offset (Fin.append u w) = offset u + offset w :=
  by simp [offset,List.ofFn_fin_append]

theorem offset_bound (w : Word n) : (offset w).natAbs ≤ n := by
  have h := decision_bound 0 (List.ofFn w)
  rw [List.length_ofFn,sub_zero] at h
  exact (Nat.le_add_right _ _).trans h

theorem pay_bounds (Λ : ℕ) (z : Layer) (x : ℤ) (a : Move) :
    -(Λ:ℝ) ≤ pay Λ z x a ∧ pay Λ z x a ≤ 1 := by
  cases a <;> cases h : z x <;> simp [pay,h,Move.reward] <;> linarith [Nat.cast_nonneg (α := ℝ) Λ]

theorem pay_stay (Λ : ℕ) (z : Layer) (x : ℤ) : 0 ≤ pay Λ z x .stay := by
  cases h : z x <;> simp [pay,h,Move.reward]

theorem pay_mono {z z' : Layer} (h : z ≤ z') (Λ : ℕ) (x : ℤ) (a : Move) :
    pay Λ z x a ≤ pay Λ z' x a := by
  have ht := Bool.le_iff_imp.mp (h x)
  by_cases hb : z x
  · simp [pay,hb,ht hb]
  cases a <;> cases he : z' x <;> simp [pay,hb,he,Move.reward]

theorem reward_bounds (Λ : ℕ) (z : Block n) (x : ℤ) (w : Word n) :
    -(Λ:ℝ)*n ≤ reward Λ z x w ∧ reward Λ z x w ≤ n := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [reward_succ,Nat.cast_succ]
    obtain ⟨hl,hu⟩ := pay_bounds Λ (z 0) x (w 0)
    obtain ⟨ha,hb⟩ := ih (Fin.tail z) ((w 0).dest x) (Fin.tail w)
    constructor <;> linarith

theorem reward_mono {z z' : Block n} (h : z ≤ z') (Λ : ℕ) (x : ℤ) (w : Word n) :
    reward Λ z x w ≤ reward Λ z' x w := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [reward_succ,reward_succ]
    exact add_le_add (pay_mono (h 0) _ _ _) (ih (fun i => h i.succ) _ _)

theorem reward_change {z z' : Block n} (i : Fin n) (h : ∀ j, j ≠ i → z j = z' j)
    (Λ : ℕ) (x : ℤ) (w : Word n) :
    |reward Λ z x w - reward Λ z' x w| ≤ 1+Λ := by
  induction n generalizing x with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [reward_succ,reward_succ]
    cases i using Fin.cases with
    | zero =>
      have he : Fin.tail z = Fin.tail z' := funext fun j => h j.succ (Fin.succ_ne_zero j)
      rw [he,add_sub_add_right_eq_sub,abs_le]
      have h₁ := pay_bounds Λ (z 0) x (w 0)
      have h₂ := pay_bounds Λ (z' 0) x (w 0)
      constructor <;> linarith
    | succ i =>
      rw [h 0 (Fin.succ_ne_zero i).symm,add_sub_add_left_eq_sub]
      exact ih i (fun j hj => h _ (by simpa using hj)) _ _

theorem reward_cast (h : n = m) (z : Block m) (x : ℤ) (w : Word m) :
    reward Λ (z ∘ Fin.cast h) x (w ∘ Fin.cast h) = reward Λ z x w := by
  subst m
  rfl

theorem reward_append (Λ : ℕ) (z : Block m) (z' : Block n) (x : ℤ) (u : Word m) (w : Word n) :
    reward Λ (Fin.append z z') x (Fin.append u w) =
      reward Λ z x u + reward Λ z' (x+offset u) w := by
  induction m generalizing x with
  | zero =>
    rw [Fin.append_left_nil z z' rfl,Fin.append_left_nil u w rfl,reward_cast]
    simp
  | succ m ih =>
    conv_lhs =>
      rw [← Fin.cons_self_tail z,← Fin.cons_self_tail u,Fin.append_cons,Fin.append_cons,
        reward_cast,reward_succ,Fin.cons_zero,Fin.cons_zero,Fin.tail_cons,Fin.tail_cons,ih]
    rw [reward_succ,offset_succ,dest_zero (u 0) x,add_assoc,add_assoc]

theorem path_to (Λ : ℕ) (z : Block n) (x y : ℤ) (h : (y-x).natAbs ≤ n) :
    ∃ w : Word n, x + offset w = y ∧ -(Λ:ℝ)*(y-x).natAbs ≤ reward Λ z x w := by
  induction n generalizing x with
  | zero =>
    have he : y = x := by omega
    exact ⟨Fin.elim0,by simp [he],by simp [he]⟩
  | succ n ih =>
    have he : ∃ a : Move, (y-a.dest x).natAbs ≤ n ∧
        -(Λ:ℝ)*(y-x).natAbs ≤ pay Λ (z 0) x a - (Λ:ℝ)*(y-a.dest x).natAbs := by
      rcases lt_trichotomy x y with hxy|hxy|hxy
      · refine ⟨.right,by simp [Move.dest]; omega,?_⟩
        rw [show (y-x).natAbs = (y-Move.right.dest x).natAbs+1 by simp [Move.dest]; omega]
        rw [Nat.cast_add,Nat.cast_one]
        linarith [(pay_bounds Λ (z 0) x .right).1]
      · exact ⟨.stay,by simp [Move.dest,hxy],by simpa [Move.dest,hxy] using pay_stay Λ (z 0) x⟩
      · refine ⟨.left,by simp [Move.dest]; omega,?_⟩
        rw [show (y-x).natAbs = (y-Move.left.dest x).natAbs+1 by simp [Move.dest]; omega]
        rw [Nat.cast_add,Nat.cast_one]
        linarith [(pay_bounds Λ (z 0) x .left).1]
    obtain ⟨a,ha,hp⟩ := he
    obtain ⟨u,hu,hq⟩ := ih (Fin.tail z) (a.dest x) ha
    refine ⟨Fin.cons a u,?_,?_⟩
    · rw [offset_succ,Fin.cons_zero,Fin.tail_cons,← add_assoc,← dest_zero]
      exact hu
    · rw [reward_succ,Fin.cons_zero,Fin.tail_cons]
      linarith

theorem offset_exists (h : (y-x).natAbs ≤ n) : ∃ w : Word n, x+offset w = y := by
  obtain ⟨w,hw,_⟩ := path_to 0 (fun _ => fun _ => false) x y h
  exact ⟨w,hw⟩

theorem measurable_pay (Λ : ℕ) (x : ℤ) (a : Move) : Measurable (fun z : Layer => pay Λ z x a) :=
  (Measurable.of_discrete (f := fun p : Bool =>
    if p then (a.reward : ℝ) else if a = .stay then 0 else -(Λ:ℝ))).comp (measurable_pi_apply x)

@[fun_prop] theorem measurable_reward (Λ : ℕ) (x : ℤ) (w : Word n) :
    Measurable (fun z : Block n => reward Λ z x w) := by
  induction n generalizing x with
  | zero => exact measurable_const
  | succ n ih =>
    exact ((measurable_pay Λ x (w 0)).comp (measurable_pi_apply 0)).add
      ((ih ((w 0).dest x) (Fin.tail w)).comp
        (Measurable.of_eval fun i : Fin n => measurable_pi_apply i.succ))

end
end KPZ.Penalty
