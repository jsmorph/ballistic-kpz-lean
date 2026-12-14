module

public import KPZ.Tilt.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Lattice.Nat

@[expose] public section

namespace KPZ.Tilt.Check

def slot (i : ℤ) : ℕ := (i+3).toNat

/-- Zero denotes a killed branch.  Otherwise the edge gives a row number plus one. -/
def target (N : ℕ) (a : ℕ → State) (e : ℕ) : Option State :=
  if e = 0 then none else some (a ((e-1)%N))

def value (N : ℕ) (v : ℕ → ℕ) (e : ℕ) : ℕ :=
  if e = 0 then 0 else v ((e-1)%N)

def charge (c : ℕ → ℕ) : ℕ :=
  35 * (c 0 + (c 1 + (c 2 + (c 4 + (c 5 + c 6))))) +
    49 * c 3 + 49 * c 7 + 25 * c 8

theorem charge_eq (c : ℕ → ℕ) :
    charge c = 35 * (∑ i ∈ sites, c (slot i)) + 49 * c 3 + 49 * c 7 + 25 * c 8 := by
  simp [charge,sites,slot]

theorem unit_cases {i : ℤ} (hi : |i| = 1) : i = 1 ∨ i = -1 := by
  rw [Int.abs_eq_natAbs] at hi
  exact Int.natAbs_eq_iff.mp (show i.natAbs = 1 by omega)

theorem bound_of_rows {N : ℕ} (hN : 0 < N) (a : ℕ → State) (v : ℕ → ℕ) (e : ℕ → ℕ → ℕ)
    (start : a 0 = initial)
    (bounds : ∀ k, k < N → ∀ i, -3 ≤ a k i ∧ a k i ≤ 3)
    (outside : ∀ k, k < N → ∀ i ∉ sites, a k i = -3)
    (off_eq : ∀ k, k < N → ∀ i ∈ sites, off (a k) i = target N a (e k (slot i)))
    (stay_eq : ∀ k, k < N → some (stay (a k)) = target N a (e k 3))
    (right_eq : ∀ k, k < N → step (a k) 1 = target N a (e k 7))
    (left_eq : ∀ k, k < N → step (a k) (-1) = target N a (e k 8))
    (pos : ∀ k, k < N → 0 < v k)
    (rate : ∀ k, k < N → 1000 * charge (fun j => value N v (e k j)) < 35 * 7988 * v k) :
    Nonempty Bound := by
  let S (s : State) := {m : ℕ | ∃ k, k < N ∧ a k = s ∧ m = v k}
  have mem {s : State} {x : ℕ} (hx : some s = target N a x) : value N v x ∈ S s := by
    unfold target at hx
    split at hx
    · contradiction
    next h => exact ⟨_,Nat.mod_lt _ hN,(Option.some.inj hx).symm,by simp [value,h]⟩
  let b (s : State) := sInf (S s)
  have cost {t : Option State} {x : ℕ} (h : t = target N a x) :
      weight b t ≤ value N v x := by
    cases t with
    | none => exact Nat.zero_le _
    | some s => exact Nat.sInf_le (mem h)
  refine ⟨⟨fun s => (S s).Nonempty,⟨v 0,0,hN,start,rfl⟩,?_,?_,?_,?_,?_,b,?_,?_⟩⟩
  · rintro s ⟨_,k,hk,rfl,_⟩
    exact bounds k hk
  · rintro s ⟨_,k,hk,rfl,_⟩
    exact outside k hk
  · rintro s ⟨_,k,hk,rfl,_⟩ i hi t ht
    exact ⟨_,mem (ht.symm.trans (off_eq k hk i hi))⟩
  · rintro s ⟨_,k,hk,rfl,_⟩
    exact ⟨_,mem (stay_eq k hk)⟩
  · rintro s ⟨_,k,hk,rfl,_⟩ d hd t ht
    rcases unit_cases hd with rfl|rfl
    · exact ⟨_,mem (ht.symm.trans (right_eq k hk))⟩
    · exact ⟨_,mem (ht.symm.trans (left_eq k hk))⟩
  · intro s hs
    obtain ⟨k,hk,_,hv⟩ := Nat.sInf_mem hs
    exact (pos k hk).trans_eq hv.symm
  · intro s hs
    obtain ⟨k,hk,rfl,hv⟩ := Nat.sInf_mem hs
    have hr := rate k hk
    rw [charge_eq,← hv] at hr
    apply lt_of_le_of_lt _ hr
    refine Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_) ?_)
    · exact Nat.mul_le_mul_left _ (Finset.sum_le_sum fun i hi => cost (off_eq k hk i hi))
    · exact Nat.mul_le_mul_left _ (cost (stay_eq k hk))
    · exact Nat.mul_le_mul_left _ (cost (right_eq k hk))
    · exact Nat.mul_le_mul_left _ (cost (left_eq k hk))

end KPZ.Tilt.Check
