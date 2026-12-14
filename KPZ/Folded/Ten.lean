module

public import KPZ.Folded.Check
import KPZ.Folded.Generate
import Mathlib.Tactic.FinCases

namespace KPZ.Folded

open Check Generate

set_option maxHeartbeats 5000000 in
private def data : ℕ × ℕ := foldedTable 10 3 1000000 99 2273
private def table (k : ℕ) := (data.1 >>> (k*62)) % 4611686018427387904
private def edges (k i : ℕ) := (data.2 >>> ((k*10+i)*32)) % 4294967296

def block (f : ℕ → Bool) (n B j : ℕ) := every (fun i => f (B*j+i)) (min B (n-B*j))

theorem blocks {f : ℕ → Bool} {n B M : ℕ} (hb : 0 < B) (hm : n ≤ B*M)
    (h : ∀ j : Fin M, block f n B j = true) : ∀ k, k < n → f k = true := by
  intro k hk
  have hj : k/B < M := (Nat.div_lt_iff_lt_mul hb).mpr (by rw [Nat.mul_comm]; exact hk.trans_le hm)
  have he := Nat.div_add_mod k B
  have hi : k%B < min B (n - B*(k/B)) := lt_min (Nat.mod_lt _ hb) (by omega)
  have hu := of_every (h ⟨_,hj⟩) _ hi
  exact (congrArg f he).symm.trans hu

set_option maxHeartbeats 30000000 in
public theorem drift_ten : Nonempty (Drift 10 3 1000000 1951157) := by
  apply checked (N := 2273) (by decide) table edges (by decide +kernel)
  apply blocks (B := 128) (M := 18) (by decide) (by decide)
  intro j
  fin_cases j <;> decide +kernel

end KPZ.Folded
