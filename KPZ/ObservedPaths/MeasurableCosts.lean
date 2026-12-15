module

public import KPZ.ObservedPaths.Costs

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

theorem measurable_word (x : ℤ) : Measurable (fun ω => word ω x) := by
  have h : Measurable (fun p : Slice × ℕ => p.1 (window 0 (2*x.natAbs+p.2))) :=
    measurable_from_prod_countable_left fun k => measurable_pi_apply (window 0 (2*x.natAbs+k))
  exact h.comp (measurable_id.prodMk Marks.measurable_level)

theorem measurable_word_pair : Measurable (fun p : Slice × ℤ => word p.1 p.2) :=
  measurable_from_prod_countable_left measurable_word

theorem measurable_bestExit (x : ℤ) :
    Measurable (fun p : (ℤ → ℝ) × History => bestExit p.1 x p.2) := by
  apply measurable_from_prod_countable_left
  intro r
  let V (w : List Move) (f : ℤ → ℝ) := value f x w
  have h : Measurable ((choices r x).sup' (choices_nonempty r x) V) :=
    Finset.measurable_sup' _ fun _ _ => measurable_const.add (measurable_pi_apply _)
  have he : (fun f => bestExit f x r) = (choices r x).sup' (choices_nonempty r x) V := by
    funext f
    rw [Finset.sup'_apply]
    rfl
  exact he ▸ h

variable {X : Type*} [MeasurableSpace X] {a : X → ℤ} {A B : X → Slice} {g : X → ℤ → ℝ}

theorem exterior_prices (ha : Measurable a) (hA : Measurable A) (hB : Measurable B)
    (hg : Measurable g) :
    Exterior (fun x => prices (a x) (A x) (B x) (g x)) := by
  let q (x : X) := (a x, word (A x) (a x))
  have hq : Measurable q := ha.prodMk (measurable_word_pair.comp (hA.prodMk ha))
  refine ⟨fun y => ?_,fun y u => ?_⟩
  · exact hq (Set.to_countable
      {p : ℤ × History | y ∈ (choices p.2 p.1).image (endpoint p.1)}).measurableSet
  exact ((measurable_of_countable (fun p : ℤ × History => (bestEntry p.2 p.1 y:ℝ))).comp hq).add
    (measurable_const.add ((measurable_bestExit _).comp
      (hg.prodMk ((measurable_word _).comp hB))))

end
end KPZ.ObservedPaths
