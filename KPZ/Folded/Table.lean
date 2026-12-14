module

public import KPZ.Folded.Basic
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace KPZ.Folded

variable {W D Q L N : ℕ} [NeZero W]

def PreservesCycle (σ : Equiv.Perm (Fin W)) : Prop :=
  ∀ i j, (j = i+1 ∨ i = j+1) ↔ (σ j = σ i+1 ∨ σ i = σ j+1)

def Equivalent (d e : State W) : Prop :=
  ∃ σ : Equiv.Perm (Fin W), PreservesCycle σ ∧ ∀ j, d j = e (σ j)

theorem Equivalent.refl (d : State W) : Equivalent d d :=
  ⟨Equiv.refl _,fun _ _ => Iff.rfl,fun _ => rfl⟩

theorem Equivalent.trans {d e f : State W} (h : Equivalent d e) (k : Equivalent e f) :
    Equivalent d f := by
  obtain ⟨σ,hσ,he⟩ := h
  obtain ⟨τ,hτ,hf⟩ := k
  exact ⟨σ.trans τ,fun i j => (hσ i j).trans (hτ _ _),fun j => (he j).trans (hf _)⟩

theorem update_equivalent (D : ℕ) {d e : State W} (σ : Equiv.Perm (Fin W))
    (hσ : PreservesCycle σ) (he : ∀ j, d j = e (σ j)) (i : Fin W) :
    Equivalent (update D d i) (update D e (σ i)) := by
  refine ⟨σ,hσ,fun j => ?_⟩
  simp only [update,gain,he,hσ i j,σ.injective.eq_iff]

/-- Each row supplies a lower bound on the potential for its orbit.  Multiple rows
may describe one orbit.  At a state in that orbit we use the largest bound. -/
theorem drift_of_table (d : Fin N → State W) (v : Fin N → ℕ) (next : Fin N → Fin W → Fin N)
    (start : ∃ n, Equivalent (initial W D) (d n))
    (closed : ∀ n i, Equivalent (update D (d n) i) (d (next n i)))
    (drift : ∀ n, L + W * v n ≤ Q * (∑ i, gain (d n) i) + ∑ i, v (next n i)) :
    Nonempty (Drift W D Q L) := by
  let S (u : State W) := {a : ℕ | ∃ n, Equivalent u (d n) ∧ a = v n}
  have hb (u : State W) : (∑ n, v n) ∈ upperBounds (S u) := by
    rintro _ ⟨n,_,rfl⟩
    exact Finset.single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (Finset.mem_univ n)
  have hB (u : State W) : BddAbove (S u) := ⟨_,hb u⟩
  have hU (n : Fin N) (u : State W) (σ : Equiv.Perm (Fin W)) (hσ : PreservesCycle σ)
      (he : ∀ j, u j = d n (σ j)) (i : Fin W) : v (next n (σ i)) ∈ S (update D u i) :=
    ⟨_,(update_equivalent D σ hσ he i).trans (closed n _),rfl⟩
  refine ⟨⟨fun u => (S u).Nonempty,?_,?_,fun u => sSup (S u),∑ n, v n,?_,?_⟩⟩
  · obtain ⟨n,hn⟩ := start
    exact ⟨v n,n,hn,rfl⟩
  · rintro u ⟨_,n,⟨σ,hσ,he⟩,_⟩ i
    exact ⟨_,hU n u σ hσ he i⟩
  · exact fun u hu => hb u (Nat.sSup_mem hu (hB u))
  · intro u hu
    obtain ⟨n,⟨σ,hσ,he⟩,hv⟩ := Nat.sSup_mem hu (hB u)
    rw [hv]
    apply (drift n).trans
    rw [← Equiv.sum_comp σ (gain (d n)),← Equiv.sum_comp σ (fun j => v (next n j))]
    refine Nat.add_le_add (le_of_eq ?_) (Finset.sum_le_sum fun i _ =>
      le_csSup (hB _) (hU n u σ hσ he i))
    simp only [gain,he]

end KPZ.Folded
