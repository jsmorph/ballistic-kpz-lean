module

public import KPZ.BoxBounds.Clocks
public import KPZ.ClockPath.Simple
public import KPZ.Records.FreeFast
public import Mathlib.Topology.UnitInterval

@[expose] public section

namespace KPZ.FreeWindow

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section

open Intervals ClockPath BoxBounds Records

variable {b m R ε A c a d e f u v q K p : ℝ} {D B : Box} {w : ℝ → Slice}
  {i j : ℤ} {s n k k₀ L : ℕ} {r : History} {π : ℝ → ℤ} {g : ℝ → ℕ}

def Allowed (w : ℝ → Slice) (a d : ℝ) (π : ℝ → ℤ) (g : ℝ → ℕ) :=
  ∀ u v, a ≤ u → u ≤ v → v ≤ d →
    g u ≤ g v ∧ ∃ B, Leg (read w u v B) (π u) (π v) (g v-g u)

theorem no_move {h : List Move} (hp : Path r i h) (hi : i ∈ D) (he : restrict D r = []) :
    h = [] := by
  induction hp with
  | nil => rfl
  | skip _ _ ih =>
    rw [restrict_cons] at he
    split at he
    · contradiction
    exact ih hi he
  | act => simp [restrict_cons,hi] at he

theorem one_step {h : List Move} (hp : Path r i h) (hi : i ∈ D)
    (hd : ∀ M : Move, M.dest i ∈ D) (he : (restrict D r).length ≤ 1) :
    Path (restrict D r) i h := by
  induction hp with
  | nil => exact .nil _
  | skip hx _ ih =>
    rw [restrict_cons] at he ⊢
    split at he
    next h =>
      rw [ite_eq_left h]
      exact .skip hx (ih hi hd (by rw [List.length_cons] at he; omega))
    next h =>
      rw [ite_eq_right h]
      exact ih hi hd he
  | act M hp =>
    rw [restrict_cons,ite_eq_left hi] at he ⊢
    have h₀ := List.length_eq_zero_iff.mp (by simpa using he)
    rw [no_move hp (hd M) h₀,h₀]
    exact .act M (.nil _)

theorem step (hc : Consistent (read w a d)) (h : ∃ B, Leg (read w a d B) i j k)
    (hi : i ∈ D) (hd : ∀ M : Move, M.dest i ∈ D) (he : (read w a d D).length ≤ 1) :
    Leg (read w a d D) i j k := by
  obtain ⟨B,hB⟩ := h
  obtain ⟨h,hp,hj,hk⟩ := hB.mono (hc.sublist (Finset.subset_union_left (s₂ := D)))
  rw [← hc D (B ∪ D) Finset.subset_union_right] at he ⊢
  exact ⟨h,one_step hp hi hd he,hj,hk⟩

end
end KPZ.FreeWindow
