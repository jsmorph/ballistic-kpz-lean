module

public import KPZ.Trials.Collect

@[expose] public section

namespace KPZ.Trials

open MeasureTheory Filter Set Penalty Road Local Junction Tests Activation
open scoped Classical
noncomputable section

variable {c : Setup} {J P T D R r t k m : ℕ} {ω : Inputs} {x y z : Point} {a b u v : ℝ}

variable {F : Filter ℕ} {C : ℕ → Setup} {p : ℝ}
variable {w : Fin k → Point} {H : ℕ}
variable {j : ℤ} {ε s s' : ℝ}

def gap (k : ℕ) : ℝ := 1/(3*((k:ℝ)+1))

def slot (i : Fin k) : ℝ := 1/3 + gap k * ((i.val:ℝ)+1)

def left (i : Fin (k+1)) : ℝ := if i.val = 0 then 0 else 1/3 + gap k * i.val

def right (i : Fin (k+1)) : ℝ := if i.val = k then 1 else 1/3 + gap k * ((i.val:ℝ)+1)

theorem gap_pos (k : ℕ) : 0 < gap k := by unfold gap; positivity

theorem gap_scale (k : ℕ) : gap k * ((k:ℝ)+1) = 1/3 := by unfold gap; field_simp

theorem gap_small (k : ℕ) : gap k ≤ 1/3 := by
  rw [← gap_scale k]
  exact le_mul_of_one_le_right (gap_pos _).le (by simp)

theorem slot_bounds (i : Fin k) : 1/3 ≤ slot i ∧ slot i ≤ 2/3 := by
  have hu := mul_le_mul_of_nonneg_left
    (show (i.val:ℝ)+1 ≤ k+1 from by gcongr; exact i.isLt.le) (gap_pos k).le
  rw [gap_scale] at hu
  unfold slot
  have := gap_pos k
  exact ⟨le_add_of_nonneg_right (by positivity),by linarith⟩

theorem between (i : Fin (k+1)) : gap k ≤ right i - left i := by
  have hu := mul_le_mul_of_nonneg_left
    (show (i.val:ℝ) ≤ k from by exact_mod_cast (Nat.le_of_lt_succ i.isLt)) (gap_pos k).le
  unfold right left
  have := mul_nonneg (gap_pos k).le (Nat.cast_nonneg (α := ℝ) i.val)
  split_ifs <;> linarith [gap_small k,gap_scale k]

structure Close (ε : ℝ) (t : ℕ) (j : ℤ) (s : ℝ) (x : Point) : Prop where
  time : |(x.1:ℝ)-s*t| ≤ ε*t
  space : |(x.2:ℝ)-s*j| ≤ ε*t

def Placed (ε : ℝ) (t : ℕ) (j : ℤ) (w : Fin k → Point) :=
  ∀ i, Close ε t j (slot i) (w i)

theorem Close.widen (h : Close ε t j s x) (he : 0 ≤ ε) : Close (2*ε) t j s x := by
  have ht : ε*t ≤ 2*ε*t := by nlinarith [Nat.cast_nonneg (α := ℝ) t]
  exact ⟨h.time.trans ht,h.space.trans ht⟩

theorem Placed.start_close (h : Placed ε t j w) (he : 0 ≤ ε) (hd : (D:ℝ) ≤ ε*t)
    (i : Fin (k+1)) : Close (2*ε) t j (left i) (start D w i) := by
  cases i using Fin.cases with
  | zero => constructor <;> simp [left] <;> positivity
  | succ i =>
    have e : left i.succ = slot i := by simp [left,slot]
    rw [e,start_next]
    refine ⟨?_,((h i).widen he).space⟩
    rw [abs_le]
    simp only [future,Int.cast_add,Int.cast_natCast]
    constructor <;> linarith [abs_le.mp (h i).time,Nat.cast_nonneg (α := ℝ) D]

theorem Placed.stop_close (h : Placed ε t j w) (he : 0 ≤ ε) (hd : (D:ℝ) ≤ ε*t)
    (i : Fin (k+1)) : Close (2*ε) t j (right i) (stop D w (finish t j) i) := by
  cases i using Fin.lastCases with
  | last => constructor <;> simp [right,finish] <;> positivity
  | cast i =>
    have e : right i.castSucc = slot i := by simp [right,slot,i.isLt.ne]
    rw [e,stop_prev]
    refine ⟨?_,((h i).widen he).space⟩
    rw [abs_le]
    simp only [past,Int.cast_sub,Int.cast_natCast]
    constructor <;> linarith [abs_le.mp (h i).time,Nat.cast_nonneg (α := ℝ) D]

end
end KPZ.Trials
