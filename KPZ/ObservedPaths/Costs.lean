module

public import KPZ.ObservedPaths.Theorem
public import KPZ.Response.CutValidity

@[expose] public section

namespace KPZ.ObservedPaths

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Intervals Response Response.Exposure Response.Meeting

variable {x y z i j k : ℤ} {a b : Move} {w u p q : List Move} {r s : History}
  {B : Box} {ω : Slice} {t N : ℝ≥0} {ξ : Timeline} {n : ℕ}

open Response.Marks (Tame level)
variable {α β : Slice} {f : ℤ → ℝ} {J : Prices}

def word (ω : Slice) (x : ℤ) := ω (window 0 (2*x.natAbs + level ω))

def choices (r : History) (x : ℤ) := (finite_paths r x).toFinset

theorem choices_nonempty (r : History) (x : ℤ) : (choices r x).Nonempty := by
  obtain ⟨w,hw,_⟩ := best_attained r x
  exact ⟨w,(finite_paths r x).mem_toFinset.mpr hw⟩

theorem choices_iff (h : Tame (level ω) ω) :
    w ∈ choices (word ω x) x ↔ Segment ω x w := by
  rw [choices,Set.Finite.mem_toFinset]
  have hi (hl : w.length ≤ x.natAbs + level ω) :
      inside (window 0 (2*x.natAbs + level ω)) x w :=
    inside.of_length (by intro i hh; rw [mem_window] at hh ⊢; omega)
  constructor
  · intro hp
    change Path (word ω x) x w at hp
    exact (hi (hp.le_depth.trans (h.bound _ _))).segment h.consistent hp
  intro hw
  obtain ⟨B,hB⟩ := Filter.Eventually.exists hw
  exact hw.at_box h.consistent (hi (hB.le_depth.trans (h.bound _ _)))

def bestEntry (r : History) (x y : ℤ) : ℕ :=
  ((choices r x).filter fun p => endpoint x p = y).sup score

def bestExit (f : ℤ → ℝ) (x : ℤ) (r : History) : ℝ :=
  (choices r x).sup' (choices_nonempty r x) (value f x)

def prices (x : ℤ) (α β : Slice) (f : ℤ → ℝ) : Prices where
  starts := (choices (word α x) x).image (endpoint x)
  nonempty := (choices_nonempty _ _).image _
  entry y := bestEntry (word α x) x y
  exit y := bestExit f y (word β y)

theorem entry_le (h : Tame (level α) α) (hp : Segment α x p) :
    (score p : ℝ) ≤ (prices x α β f).entry (endpoint x p) := by
  change (score p : ℝ) ≤ (bestEntry _ _ _ : ℝ)
  exact Nat.cast_le.mpr (Finset.le_sup (f := score)
    (Finset.mem_filter.mpr ⟨(choices_iff h).mpr hp,rfl⟩))

theorem entry_exists (h : Tame (level α) α) (hy : y ∈ (prices x α β f).starts) :
    ∃ p, Segment α x p ∧ endpoint x p = y ∧ (prices x α β f).entry y = (score p:ℝ) := by
  let F := (choices (word α x) x).filter fun p => endpoint x p = y
  obtain ⟨p,hp,he⟩ := Finset.mem_image.mp hy
  have hf : F.Nonempty := ⟨p,Finset.mem_filter.mpr ⟨hp,he⟩⟩
  obtain ⟨q,hq,he⟩ := F.exists_mem_eq_sup hf score
  obtain ⟨hmem,hy⟩ := Finset.mem_filter.mp hq
  exact ⟨q,(choices_iff h).mp hmem,hy,congrArg Nat.cast he⟩

theorem starts_mem (h : Tame (level α) α) (hp : Segment α x p) :
    endpoint x p ∈ (prices x α β f).starts :=
  Finset.mem_image_of_mem _ ((choices_iff h).mpr hp)

theorem exit_le (h : Tame (level β) β) (hq : Segment β y q) :
    value f y q ≤ (prices x α β f).exit y :=
  Finset.le_sup' _ ((choices_iff h).mpr hq)

theorem exit_exists (h : Tame (level β) β) (y : ℤ) :
    ∃ q, Segment β y q ∧ (prices x α β f).exit y = value f y q := by
  obtain ⟨q,hq,he⟩ := Finset.exists_mem_eq_sup' (choices_nonempty (word β y) y) (value f y)
  exact ⟨q,(choices_iff h).mp hq,he⟩

end
end KPZ.ObservedPaths
