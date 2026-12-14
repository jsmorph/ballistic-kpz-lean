module

public import KPZ.Road.Travel

@[expose] public section

namespace KPZ.Road

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty

def loc : {n : ℕ} → Word n → ℕ → ℤ
  | 0, _, _ => 0
  | _+1, _, 0 => 0
  | _+1, u, i+1 => (u 0).dest 0 + loc (Fin.tail u) i

variable {Λ n R i : ℕ} {x y : ℤ}

@[simp] theorem loc_zero (u : Word n) : loc u 0 = 0 := by cases n <;> rfl

theorem loc_succ (u : Word (n+1)) (i : ℕ) :
    loc u (i+1) = (u 0).dest 0 + loc (Fin.tail u) i := rfl

theorem loc_last (u : Word n) : loc u n = offset u := by
  induction n with
  | zero => simp
  | succ n ih => rw [loc_succ,ih,offset_succ]

theorem loc_step (u : Word n) (hi : i < n) :
    loc u (i+1) = (u ⟨i,hi⟩).dest (loc u i) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rw [loc_succ,loc_zero,loc_zero,add_zero]; rfl
    | succ i =>
      rw [loc_succ,loc_succ u i,ih _ (by omega),
        dest_zero _ (loc (Fin.tail u) i),dest_zero (u ⟨i+1,hi⟩) (_+_),← add_assoc]
      rfl

theorem loc_step_abs (u : Word n) (hi : i < n) : |loc u (i+1)-loc u i| ≤ 1 := by
  rw [loc_step u hi]
  cases u ⟨i,hi⟩ <;> simp [Move.dest]

theorem loc_bound (u : Word n) (hi : i ≤ n) : (loc u i).natAbs ≤ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h := loc_step_abs u (by omega : i < n)
    rw [abs_le] at h
    specialize ih (by omega)
    omega

def Confined (R : ℕ) (x : ℤ) (u : Word n) : Prop :=
  ∀ i, i ≤ n → (x + loc u i).natAbs ≤ R

theorem confined_full {u : Word n} (hr : n ≤ R) : Confined R 0 u := by
  intro i hi
  rw [zero_add]
  exact (loc_bound u hi).trans (hi.trans hr)

theorem Confined.start {u : Word n} (h : Confined R x u) : x.natAbs ≤ R := by simpa using h 0 (by omega)

theorem Confined.tail {u : Word (n+1)} (h : Confined R x u) :
    Confined R ((u 0).dest x) (Fin.tail u) := by
  intro i hi
  have hi' := h (i+1) (by omega)
  rwa [loc_succ,← add_assoc,← dest_zero] at hi'

theorem Confined.cons {a : Move} {u : Word n} (hx : x.natAbs ≤ R)
    (h : Confined R (a.dest x) u) : Confined R x (Fin.cons a u) := by
  intro i hi
  cases i with
  | zero => simpa
  | succ i =>
    rw [loc_succ,Fin.cons_zero,Fin.tail_cons,← add_assoc,← dest_zero]
    exact h _ (by omega)

theorem confined_to (Λ : ℕ) (z : Block n) (hx : x.natAbs ≤ R) (hy : y.natAbs ≤ R)
    (h : (y-x).natAbs ≤ n) :
    ∃ u : Word n, x+offset u = y ∧ Confined R x u ∧
      -(Λ:ℝ)*(y-x).natAbs ≤ reward Λ z x u := by
  induction n generalizing x with
  | zero =>
    have he : y = x := by omega
    exact ⟨Fin.elim0,by simp [he],by intro i hi; simp [show i = 0 by omega,hx],by simp [he]⟩
  | succ n ih =>
    have hm : ∃ a : Move, (a.dest x).natAbs ≤ R ∧ (y-a.dest x).natAbs ≤ n ∧
        -(Λ:ℝ)*(y-x).natAbs ≤ pay Λ (z 0) x a - (Λ:ℝ)*(y-a.dest x).natAbs := by
      rcases lt_trichotomy x y with hxy|hxy|hxy
      · refine ⟨.right,by simp [Move.dest]; omega,by simp [Move.dest]; omega,?_⟩
        rw [show (y-x).natAbs = (y-Move.right.dest x).natAbs+1 by simp [Move.dest]; omega]
        rw [Nat.cast_add,Nat.cast_one]
        linarith [(pay_bounds Λ (z 0) x .right).1]
      · exact ⟨.stay,hx,by simp [Move.dest,hxy],by simpa [Move.dest,hxy] using pay_stay Λ (z 0) x⟩
      · refine ⟨.left,by simp [Move.dest]; omega,by simp [Move.dest]; omega,?_⟩
        rw [show (y-x).natAbs = (y-Move.left.dest x).natAbs+1 by simp [Move.dest]; omega]
        rw [Nat.cast_add,Nat.cast_one]
        linarith [(pay_bounds Λ (z 0) x .left).1]
    obtain ⟨a,hx',ha,hp⟩ := hm
    obtain ⟨u,hu,hc,hq⟩ := ih (Fin.tail z) hx' ha
    refine ⟨Fin.cons a u,?_,hc.cons hx,?_⟩
    · rw [offset_succ,Fin.cons_zero,Fin.tail_cons,← add_assoc,← dest_zero]
      exact hu
    · rw [reward_succ,Fin.cons_zero,Fin.tail_cons]
      linarith

theorem Confined.reward_eq {u : Word n} (hc : Confined R x u)
    {z z' : Block n} (h : ∀ i y, y.natAbs ≤ R → z i y = z' i y) (Λ : ℕ) :
    reward Λ z x u = reward Λ z' x u := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [reward_succ,reward_succ,ih hc.tail (z := Fin.tail z) (z' := Fin.tail z') (fun i => h i.succ)]
    simp only [pay,h 0 x hc.start]

theorem travel_word (Λ : ℕ) (z : Environment) (X : ℤ → ℤ) (j x : ℤ) (u : Word n)
    (h : ∀ i : ℕ, i ≤ n → X (j+i) = x+loc u i) :
    travel Λ z X j n = v Λ * (tau Λ:ℝ) * n - reward Λ (Penalty.window z j n) x u := by
  induction n generalizing j x with
  | zero => simp
  | succ n ih =>
    have ht (i : ℕ) (hi : i ≤ n) :
        X (j+1+i) = (u 0).dest x + loc (Fin.tail u) i := by
      rw [show j+1+i = j+↑(i+1) by omega,h _ (by omega),loc_succ,← add_assoc,← dest_zero]
    have he : X j = x := by simpa using h 0 (by omega)
    have he' : X (j+1) = (u 0).dest x := by simpa using ht 0 (by omega)
    conv_lhs => rw [Nat.add_comm n 1,travel_add,Nat.cast_one,ih _ _ _ ht]
    rw [reward_succ,window_tail,show Penalty.window z j (n+1) 0 = z j by simp [Penalty.window]]
    simp only [travel,Finset.sum_range_one,Nat.cast_zero,add_zero,he,he',stepCost,
      direction_move,cost,Nat.cast_add,Nat.cast_one]
    ring

end
end KPZ.Road
