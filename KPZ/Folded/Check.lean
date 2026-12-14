module

public import KPZ.Folded.Table

@[expose] public section

namespace KPZ.Folded.Check

def every (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && every f n

def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => f n + total f n

theorem of_every {f : ℕ → Bool} {n : ℕ} (h : every f n = true) :
    ∀ i, i < n → f i = true := by
  induction n with
  | zero => exact fun i hi => (Nat.not_lt_zero i hi).elim
  | succ n ih =>
    rw [every,Bool.and_eq_true] at h
    intro i hi
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|hl
    · exact h.1
    · exact ih h.2 i hl

theorem total_eq_sum (f : ℕ → ℕ) (n : ℕ) : total f n = ∑ i : Fin n, f i := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,Finset.sum_range_succ,add_comm]

/-- Bit positions 0–31 hold the potential.  Each gap takes three bits. -/
def potential (s : ℕ) := s % 4294967296
def gap (s i : ℕ) := (s >>> (32 + 3*i)) % 8
def inc (s i : ℕ) := if Nat.beq (gap s i) 0 then 1 else 0

def change (W D s i j : ℕ) : ℕ :=
  let a := gap s i
  let b := gap s j
  if Nat.blt D a then b
  else if Nat.beq j i then a + inc s i - 1
  else
    let near := Nat.beq j ((i+1)%W) || Nat.beq i ((j+1)%W)
    min (D+1) ((if near then min b a else b) + inc s i)

/-- An edge stores the target row, orientation, and shift, in that order. -/
def transform (W e j : ℕ) :=
  if Nat.beq ((e/W)%2) 0 then (e%W+j)%W else (W-j+e%W)%W

def initialOK (W D s : ℕ) := every (fun i =>
  Nat.beq (gap s i) (if Nat.beq i 0 then 0 else D+1)) W

def closes (W D s t e i : ℕ) := every (fun j =>
  Nat.beq (change W D s i j) (gap t (transform W e j))) W

def target (W N e : ℕ) := e / (2*W) % N

def row (W D Q L N : ℕ) (table : ℕ → ℕ) (edges : ℕ → ℕ → ℕ) (k : ℕ) : Bool :=
  let s := table k
  let t := fun i => table (target W N (edges k i))
  Nat.ble (L + W * potential s) (Q * total (inc s) W + total (fun i => potential (t i)) W)
  && every (fun i => closes W D s (t i) (edges k i) i) W

variable {W D Q L N : ℕ} [NeZero W]

def decode (W s : ℕ) : State W := fun i => gap s i

theorem change_eq (D s : ℕ) (i j : Fin W) :
    change W D s i j = update D (decode W s) i j := by
  by_cases hi : gap s i = 0 <;>
    simp [change,update,gain,decode,inc,Fin.ext_iff,Fin.val_add,hi]

theorem transform_perm (e : ℕ) :
    ∃ σ : Equiv.Perm (Fin W), PreservesCycle σ ∧ ∀ j : Fin W, (σ j).val = transform W e j := by
  let k := Fin.ofNat W e
  have hk : k.val = e%W := Fin.val_ofNat W e
  by_cases he : (e/W)%2 = 0
  · refine ⟨Equiv.addLeft k,?_,?_⟩
    · intro i j
      change _ ↔ (k+j = k+i+1 ∨ k+i = k+j+1)
      rw [add_assoc,add_assoc,add_right_inj,add_right_inj]
    · intro j
      change (k+j).val = _
      simp [transform,he,Fin.val_add,hk]
  · refine ⟨Equiv.subLeft k,?_,?_⟩
    · intro i j
      change _ ↔ (k-j = k-i+1 ∨ k-i = k-j+1)
      rw [sub_add,sub_add,sub_right_inj,sub_right_inj,eq_sub_iff_add_eq,
        eq_sub_iff_add_eq,eq_comm (a := _+1),eq_comm (a := _+1),or_comm]
    · intro j
      change (k-j).val = _
      simp [transform,he,Fin.val_sub,hk]

theorem closes_correct {s t e : ℕ} (i : Fin W)
    (h : closes W D s t e i = true) : Equivalent (update D (decode W s) i) (decode W t) := by
  obtain ⟨σ,hσ,he⟩ := transform_perm (W := W) e
  refine ⟨σ,hσ,fun j => ?_⟩
  have hj := of_every h j j.isLt
  rw [Nat.beq_eq,change_eq] at hj
  exact hj.trans (congrArg (gap t) (he j).symm)

theorem initial_correct {s : ℕ} (h : initialOK W D s = true) : initial W D = decode W s := by
  funext i
  have hi := of_every h i i.isLt
  simp only [Nat.beq_eq] at hi
  simpa only [initial,decode,Fin.ext_iff,Fin.val_zero] using hi.symm

theorem checked (hn : 0 < N) (table : ℕ → ℕ) (edges : ℕ → ℕ → ℕ)
    (start : initialOK W D (table 0) = true)
    (check : ∀ k, k < N → row W D Q L N table edges k = true) :
    Nonempty (Drift W D Q L) := by
  let next (k : Fin N) (i : Fin W) : Fin N :=
    ⟨target W N (edges k i),Nat.mod_lt _ hn⟩
  refine drift_of_table (fun k => decode W (table k)) (fun k => potential (table k)) next ?_ ?_ ?_
  · refine ⟨⟨0,hn⟩,?_⟩
    rw [initial_correct start]
    exact Equivalent.refl _
  · intro k i
    have h := check k k.isLt
    rw [row,Bool.and_eq_true] at h
    exact closes_correct i (of_every h.2 i i.isLt)
  · intro k
    have h := check k k.isLt
    simp only [row,Bool.and_eq_true,Nat.ble_eq,total_eq_sum,inc,Nat.beq_eq] at h
    exact h.1

end KPZ.Folded.Check
