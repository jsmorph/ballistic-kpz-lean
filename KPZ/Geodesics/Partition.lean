module

public import KPZ.Geodesics.Geodesic

@[expose] public section

namespace KPZ.Geodesics

open MeasureTheory Filter Set Topology
open KPZDirectedLandscape
open scoped NNReal ENNReal
noncomputable section

open Real Intrinsic Intervals Calibration Fields
open Comparison Comparison.Endpoint Comparison.Shape Comparison.Motion

variable {W A : ℕ → ℝ} {k l : ℕ → ℕ} {ν : FieldLaw} {F : Passage}
  {D B C p G M R L r x y z s t u a b c d : ℝ} {N T J : ℝ≥0}
  {i j m o : ℤ} {n : ℕ} {ρ : Timeline}
  {K : ℕ} {w α : ℝ}
  {ι : Type*} {l₀ : Filter ι} {X : ι → Model K B R C p r L}
  {a₀ d₀ u₀ v₀ w₀ : ℤ} {Z : ℤ → ℤ}
  {v : ℝ} {Y : Model K B R C p r L}
  {γ : ℝ → ℝ}

theorem Geodesic.partition (h : Geodesic F s t x y γ)
    (u : ℕ → ℝ) (hu : StrictMonoOn u (Iic n)) (hs : u 0 = s) (ht : u n = t) :
    ∑ j : Fin n, fieldAt F (u j) (u (j.val+1))
      (hu (le_of_lt j.isLt) j.isLt (Nat.lt_succ_self _)) (γ (u j)) (γ (u (j.val+1))) =
        fieldAt F s t h.forward x y := by
  let f (j : ℕ) (hj : j < n) :=
    fieldAt F (u j) (u (j+1)) (hu hj.le hj (Nat.lt_succ_self _)) (γ (u j)) (γ (u (j+1)))
  have h₀ : 1 ≤ n := Nat.pos_of_ne_zero fun hn => by
    subst n
    exact h.forward.ne (hs.symm.trans ht)
  have h₁ (m : ℕ) (hm : 1 ≤ m) (hm' : m ≤ n) :
      ∑ j : Fin m, f j (j.isLt.trans_le hm') =
        fieldAt F (u 0) (u m) (hu (Nat.zero_le _) hm' hm) (γ (u 0)) (γ (u m)) := by
    induction m,hm using Nat.le_induction with
    | base =>
      rw [Fin.sum_univ_one]
      rfl
    | succ m hm ih =>
      have hem : m ≤ n := (Nat.le_succ _).trans hm'
      have hui : u 0 < u m := hu (Nat.zero_le _) hem hm
      have hum : u m < u (m+1) := hu hem hm' (Nat.lt_succ_self _)
      have hut : u (m+1) ≤ t := ht ▸ hu.monotoneOn hm' (le_refl n) hm'
      rw [Fin.sum_univ_castSucc,h.chain _ _ _ hs.ge hui hum hut]
      exact congrArg (· + f m hm') (ih hem)
  have hv := h₁ n h₀ le_rfl
  simpa only [hs,ht,h.start,h.finish] using hv

end
end KPZ.Geodesics
