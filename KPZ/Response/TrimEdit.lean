module

public import KPZ.Response.BandExcursion

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Coarse

open Band

variable {S : Set ℝ} {y z : Input} {x c : ℤ} {u v a b : ℝ} {w : List Move} {t : ℝ≥0}
    {D : Box}

private theorem silent {r s : History} (hp : Path s x []) (h : r.Sublist s) :
    Path r x [] := by
  induction h with
  | slnil => exact .nil _
  | cons _ _ ih =>
    cases hp with
    | skip _ h => exact ih h
  | cons_cons _ _ ih =>
    cases hp with
    | skip hi h => exact .skip hi (ih h)

theorem Edit.old_path (h : Edit S u v D y z) (p : Segment (read z a b) x w)
    (hd : w = [] ∨ Avoids D x w) : Segment (read y a b) x w := by
  rcases hd with rfl|hd
  · filter_upwards [p] with B hp using silent hp (h.add _ _ _)
  exact h.unchanged p hd

theorem Edit.trim (h : Edit S u v (Band.inner t c) y z)
    (hu : u ∈ S) (hv : v ∈ S) (huv : u ≤ v) (hp : Segment (read z u v) x w) :
    Segment (read y u v) x w ∨
    ∃ a ∈ S, ∃ b ∈ S, u ≤ a ∧ a ≤ b ∧ b ≤ v ∧ ∃ r f g,
      w = r++f++g ∧ Segment (read y u a) x r ∧ endpoint x r ∈ core t c ∧
      Segment (read z a b) (endpoint x r) f ∧ endpoint (endpoint x r) f ∈ core t c ∧
      Segment (read y b v) (endpoint (endpoint x r) f) g ∧
      Part z u a b v x w (endpoint x r) f := by
  by_cases he : Hits (core t c) x w
  swap
  · exact .inl (h.unchanged hp ((avoids_iff.mpr he).subset (inner_core _ _)))
  obtain ⟨r,q,rfl,hr,h₁⟩ := first he
  obtain ⟨f,g,rfl,hf,h₂⟩ := last (Hits.start hr : Hits (core t c) (endpoint x r) q)
  obtain ⟨a,ha,h₃,h₄,h₅,h₆⟩ := h.new.cut hu hv huv hp
  obtain ⟨b,hb,h₇,h₈,h₉,h₁₀⟩ := h.new.cut ha hv h₄ h₆
  exact .inr ⟨a,ha,b,hb,h₃,h₇,h₈,r,f,g,(List.append_assoc ..).symm,
    h.old_path h₅ h₁,hr,h₉,hf,h.old_path h₁₀ h₂,
    r,g,(List.append_assoc ..).symm,h₅,rfl,h₉,h₁₀⟩

end Coarse

end Coordinates

end Response

end
end KPZ
