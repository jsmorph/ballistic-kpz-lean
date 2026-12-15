module

public import KPZ.NestReplace.Basic

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Nest

open Coarse Band

variable {S : Set ℝ} {y z : Input} {i j x : ℤ} {u v a b K L N : ℝ}
  {p q w f : List Move} {J : Problem N} {F : Frame} {e : Ends} {D : Box}

theorem away_segment (hy : Sound S y) (hz : Sound S z)
    (he : Set.EqOn y z (rectangle u v D)ᶜ)
    (hp : Segment (read y a b) x w) (hd : Avoids D x w) :
    Segment (read z a b) x w := by
  obtain ⟨B,hB,hp⟩ := ((confined x w).and hp).exists
  have hi : inside (B \ D) x w :=
    inside.of_visits fun _ hv => Finset.mem_sdiff.mpr ⟨hv.mem hB,hd _ hv⟩
  have hs : read y a b (B \ D) = read z a b (B \ D) :=
    local_read fun _ _ _ _ hj => he fun h => (Finset.mem_sdiff.mp hj).2 h.2.2
  apply hi.segment (hz.reg.consistent _ _)
  rw [← hs,← hy.reg.consistent a b _ B Finset.sdiff_subset]
  exact hi.restrict hp

variable (h : Replacement F S u v K D y z J e)

include h

theorem Replacement.same (_ha : a ∈ S) (_hb : b ∈ S) (_hab : a ≤ b)
    (hs : b ≤ u ∨ v ≤ a) : read y a b = read z a b := by
  funext B
  apply local_read
  intro m h₁ h₂ i _
  apply h.eq
  rintro ⟨h₃,h₄,_⟩
  change ⌊u⌋ ≤ m at h₃
  change m < ⌈v⌉ at h₄
  rcases hs with hs|hs
  · obtain ⟨k,hk⟩ := h.int_left
    have hb : ⌈b⌉ ≤ k := Int.ceil_le.mpr (by rwa [← hk])
    rw [hk,Int.floor_intCast] at h₃
    omega
  obtain ⟨k,hk⟩ := h.int_right
  have ha : k ≤ ⌊a⌋ := Int.le_floor.mpr (by rwa [← hk])
  rw [hk,Int.ceil_intCast] at h₄
  omega

theorem Replacement.start : 0 ≤ u := h.ready.lo.trans h.low

theorem Replacement.stop : v ≤ N := h.high.trans h.ready.hi


end Nest

end Coordinates

end Response

end
end KPZ
