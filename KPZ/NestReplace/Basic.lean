module

public import KPZ.Response.CoarseTrace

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

def adj (D : Box) (x : ℤ) := ∃ i ∈ D, |x-i| ≤ 1

structure Replacement (F : Frame) (S : Set ℝ) (u v K : ℝ) (D : Box) (y z : Input)
    (J : Problem N) (e : Ends) : Prop where
  ready : F.Ready S N
  low : F.low ≤ u
  left : u ∈ S
  order : u ≤ v
  right : v ∈ S
  high : v ≤ F.top
  old : Sound S y
  new : Sound S z
  eq : Set.EqOn y z (rectangle u v D)ᶜ
  int_left : ∃ k : ℤ, u = k
  int_right : ∃ k : ℤ, v = k
  k : 0 ≤ K
  valid : J.Valid y
  valid' : J.Valid z
  index : e.i ∈ J.starts
  front : Segment (read y 0 F.low) (J.site e.i) e.p
  back : Segment (read y F.top N) e.z e.q
  finish : endpoint e.z e.q ∈ J.stops
  budget : |J.maximum y - e.base J F| ≤ K
  join : ∀ {r}, r = y ∨ r = z → ∀ a ∈ S, u ≤ a → a ≤ v → ∀ j, adj D j →
    (∃ p, Segment (read r F.low a) (e.tip J) p ∧ endpoint (e.tip J) p = j ∧
      -K ≤ earned F.low a p) ∧
    (∃ q, Segment (read r a F.top) j q ∧ endpoint j q = e.z ∧ -K ≤ earned a F.top q)
  cap : ∀ a ∈ S, ∀ b ∈ S, u ≤ a → a ≤ b → b ≤ v → ∀ j w, adj D j →
    Segment (read z a b) j w → earned a b w ≤ K

end Nest

end Coordinates

end Response

end
end KPZ
