module

public import KPZ.FiniteCheck
public import KPZ.Tilt.Digits

@[expose] public section

namespace KPZ.Tilt.Check

open FiniteCheck

def same (f : ℕ → ℕ) (s : ℕ) :=
  let test := fun i => Nat.beq (f i) (digit s i)
  test 0 && test 1 && test 2 && test 4 && test 5 && test 6

def resolves (N : ℕ) (a : ℕ → ℕ) (e : ℕ) (t : Option (ℕ → ℕ)) : Bool :=
  match t with
  | none => Nat.beq e 0
  | some f => Nat.blt 0 e && same f (a ((e-1)%N))

def row (N : ℕ) (a v : ℕ → ℕ) (e : ℕ → ℕ → ℕ) (k : ℕ) :=
  Nat.blt 0 (v k) &&
    Nat.blt (1000 * charge (fun j => value N v (e k j))) (35 * 7988 * v k) &&
    every (fun j => resolves N a (e k j) (branch (a k) j)) 9

theorem same_correct {f : ℕ → ℕ} {s : ℕ} (h : same f s = true) : read f = decode s := by
  simp only [same,Bool.and_eq_true,Nat.beq_eq] at h
  funext j
  by_cases hj : j ∈ sites
  · simp only [decode,read,hj,ite_true]
    rcases mem_sites.mp hj with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [slot,h]
  · simp [decode,read,hj]

theorem resolves_correct {N : ℕ} {a : ℕ → ℕ} {e : ℕ} {t : Option (ℕ → ℕ)}
    (h : resolves N a e t = true) : t.map read = target N (fun k => decode (a k)) e := by
  cases t with
  | none =>
    simp only [resolves,Nat.beq_eq] at h
    simp [h,target]
  | some f =>
    simp only [resolves,Bool.and_eq_true,Nat.blt_eq] at h
    simp [target,h.1.ne',same_correct h.2]

theorem checked {N : ℕ} (hN : 0 < N) (a v : ℕ → ℕ) (e : ℕ → ℕ → ℕ) (start : a 0 = 0)
    (ok : ∀ k, k < N → row N a v e k = true) : Nonempty Bound := by
  simp only [row,Bool.and_eq_true,Nat.blt_eq] at ok
  have he (k : ℕ) (hk : k < N) (j : ℕ) (hj : j < 9) :=
    resolves_correct (of_every (ok k hk).2 j hj)
  refine bound_of_rows hN (fun k => decode (a k)) v e ?_ (fun _ _ => decode_bounds _)
    (fun _ _ _ h => decode_outside _ h) ?_ ?_ ?_ ?_
    (fun k hk => (ok k hk).1.1) (fun k hk => (ok k hk).1.2)
  · funext i
    simp [start,decode,read,digit,initial]
  · intro k hk i hi
    have hm := mem_sites.mp hi
    exact (off_eq _ hi).trans (he k hk (slot i) (by unfold slot; omega))
  · exact fun k hk => (stay_eq _).trans (he k hk 3 (by decide))
  · exact fun k hk => (right_eq _).trans (he k hk 7 (by decide))
  · exact fun k hk => (left_eq _).trans (he k hk 8 (by decide))

end KPZ.Tilt.Check
