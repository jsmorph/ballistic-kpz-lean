module

public import KPZ.SelectedPaths.Arms.Fixed

@[expose] public section

namespace KPZ.SelectedPaths.Arms

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open Penalty Road Local Junction Hull Lower Sharp

noncomputable section

open Panels

variable {g : Grid} {c : Setup} {i k : ℤ}

abbrev Sample (g : Grid) := (ℤ → Fin g.rows) × Inputs

def relative (g : Grid) (k : ℤ) (a : Fin g.rows) := phase g 0 (k-a.val)

theorem relative_twice (g : Grid) (k : ℤ) : Function.Involutive (relative g k) := by
  intro a
  apply Fin.ext
  rw [← Int.ofNat_inj,relative,relative,phase_val,phase_val,mul_zero,sub_zero,sub_zero,
    Int.sub_emod_emod,sub_sub_cancel,Int.emod_eq_of_lt (Int.natCast_nonneg _)
      (Int.ofNat_lt.mpr a.isLt)]

def offsets (g : Grid) (i k : ℤ) (θ : ℤ → Fin g.rows) : Phases g :=
  (relative g k (θ i),relative g k (θ (i+1)))

def crossing (c : Setup) (i k : ℤ) (ξ : Sample g) :=
  costAt c i k (offsets g i k ξ.1) ξ.2

def site (c : Setup) (i : ℤ) (ξ : Sample g) :=
  ((c.label true).route (place g c i (ξ.1 i).val)).site (ink i ξ.2)

def center (c : Setup) (i k : ℤ) (ξ : Sample g) :=
  pointAt (site c i ξ) (place g c i k).1

def mark (c : Setup) (i k : ℤ) (ξ : Sample g) : Marked :=
  ⟨center c i k ξ, localValue c.Λ c.r (c.label true) (place g c i (ξ.1 i).val)
    (center c i k ξ) (ink i ξ.2) / c.β⟩

theorem relative_foot (hg : FrameAt g c) (i k : ℤ) (a : Fin g.rows) :
    (fresh (relative g k a)).foot c i k =
      (c.label true).anchor (place g c i a.val) (turns g 0 (k-a.val)) := by
  let j := turns g 0 (k-a.val)
  have he : k-((relative g k a).val:ℤ) = row g 0 j+a.val := by
    unfold j relative
    linarith only [unravel g 0 (k-a.val)]
  have hz : tile 0 0 = 0 := by simp [tile]
  rw [Wall.foot,fresh,he,← zero_add i,place_add,place_period hg,← advance_eq,hz,
    c.base_advance,c.base_zero,← Label.anchor_shift,zero_add,zero_add]

theorem relative_site (hg : FrameAt g c) (i k : ℤ) (ξ : Sample g) :
    ((fresh (relative g k (ξ.1 i))).road c i k).site (ink i ξ.2) = site c i ξ := by
  rw [Wall.road,relative_foot hg,Label.route_anchor,site]

theorem relative_center (hg : FrameAt g c) (i k : ℤ) (ξ : Sample g) :
    (fresh (relative g k (ξ.1 i))).center c i k (ink i ξ.2) = center c i k ξ := by
  rw [Wall.center,relative_site hg,center]

theorem center_time (hg : FrameAt g c) (i k : ℤ) (ξ : Sample g) :
    time c (center c i k ξ) = levelTime g i k := by
  rw [← relative_center hg,Wall.center_time _ hg]

theorem relative_mark (hg : FrameAt g c) (i k : ℤ) (ξ : Sample g) :
    (fresh (relative g k (ξ.1 i))).middle c i k (ink i ξ.2) = mark c i k ξ := by
  simp only [Wall.middle,relative_center hg,relative_foot hg,localValue_anchor c.layers,mark]

end
end KPZ.SelectedPaths.Arms
