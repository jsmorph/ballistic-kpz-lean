module

public import KPZ.Intervals.Composition
public import KPZ.Height

@[expose] public section

namespace KPZ.ClockPath

open Intervals Filter Topology

structure Regular (w : ℝ → Slice) : Prop where
  zero : ∀ t, t ≤ 0 → w t = empty
  consistent : ∀ t, Consistent (w t)
  «prefix» : ∀ {s t : ℝ}, s ≤ t → ∀ B, (w s B).IsPrefix (w t B)
  right : ∀ t B, ∀ᶠ u in 𝓝[>] t, w u B = w t B

def Simple (w : ℝ → Slice) : Prop :=
  ∀ t B, ∀ᶠ u in 𝓝[<] t, (w t B).length ≤ (w u B).length + 1

end KPZ.ClockPath
