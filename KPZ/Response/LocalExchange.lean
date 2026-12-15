module

public import KPZ.Response.ShellTrials
public import KPZ.Response.OpportunityMass

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

open Trials

namespace Shell

/-- Uniform constants for the estimates of §§27–30.  The mass of one
system is at most H n^d, and its discarded mass at most H n^(-2d). -/
structure Parameters where
  a : ℝ
  a_pos : 0 < a
  a_le : a ≤ 1
  d : ℝ
  d_pos : 0 < d
  d_le : d ≤ 1
  H : ℝ
  H_pos : 0 < H
  C : ℝ
  C_pos : 0 < C
  r : ℝ
  r_pos : 0 < r
  depth : ℕ
  lower : ℝ
  lower_pos : 0 < lower
  upper : ℝ
  k : ℝ
  k_pos : 0 < k
  shell_rate : 100 * (20+upper) ≤ k * lower
  row_rate : 200 * (20+lower) ≤ k * lower

variable {M D : ℕ}

/-- A one-system set for (plm), including the original meeting and diameter
tests on all except a fortieth of the radii. -/
structure Encounter (p : Parameters) (e : Experiment) (n N : ℝ≥0) (M : ℕ) where
  good : Set Sample
  meet : Fin M → Set Sample
  measurable : MeasurableSet good
  total : (mass e N).real Set.univ ≤ p.H*(n:ℝ)^p.d
  lost : (mass e N).real goodᶜ ≤ p.H*(n:ℝ)^(-2*p.d)
  frequency : good ⊆ Frequent 40 meet

/-- Agreement with the original data after every admissible filling, up to
sets of fresh filling law zero. -/
def aligns {C : ℝ} (e f : Experiment) (N : ℝ≥0) (L : ℝ)
    (g : Grid D M) (E : Fin D → Fin M → Set Points) (a : g.Actions C)
    (i : Fin M) (q : Points) (x : (a i).space) :=
  ∀ᵐ u ∂freshLaw, replace (g.window i).hole q u ∈ all E i →
    Aligned e f N L (g.window i) q (replace (g.window i).hole ((a i).apply (q,x)) u)

/-- The geometric estimates preceding the choice of the swap. -/
structure Comparison (p : Parameters) (e f : Experiment) (n N : ℝ≥0) (b : ℝ) where
  M : ℕ
  D : ℕ
  many : p.lower*log n ≤ M
  shells : (D:ℝ) ≤ p.upper*log n
  g : Grid D M
  depth : g.depth ≤ p.depth
  L : ℝ
  large : (log n)^b ≤ L
  small : L ≤ n
  E : Fin D → Fin M → Set Points
  events : Events g E
  tail : Tail N g E p.k
  R : Fin M → Set Pair
  row_measurable : ∀ i, MeasurableSet (R i)
  row_support : ∀ i, Local (g.rows i) (fun u => u ∈ R i)
  row_fail : ∀ i, freshLaw.real (R i)ᶜ ≤ exp (-p.k)
  a : g.Actions p.C
  left : Encounter p e n N M
  right : Encounter p f n N M
  confined : ∀ᵐ q ∂pairLaw N, q ∈ left.good ×ˢ right.good → ∀ i, q ∈ all E i →
    Originals e f N L (g.window i) q
  matching : ∀ᵐ q ∂pairLaw N, q ∈ left.good ×ˢ right.good → ∀ i, q ∈ all E i →
    (group q).2 ∈ R i → q.1 ∈ left.meet i → q.2 ∈ right.meet i →
    2*p.r ≤ (a i).ν.real {x | aligns e f N L g E a i q x}

variable {p : Parameters} {e f : Experiment} {n N : ℝ≥0} {b : ℝ}

theorem Comparison.geometry (h : Comparison p e f n N b) (B : ℕ) :
    Trial.Geometry e f h.L p.r (h.events.trial h.a N B)
      h.left.good h.right.good h.left.meet h.right.meet (test h.R) := by
  refine ⟨h.left.frequency,h.right.frequency,?_,?_⟩
  · filter_upwards [h.confined] with q hq hg i hi
    exact hq hg i ((h.g.split_tests h.E i) ▸ (show q ∈ h.g.inner h.E i ∩ h.g.outer h.E i from hi))
  · filter_upwards [h.matching] with q hq hg i hi hR hl hr
    have he : q ∈ all h.E i := by rw [← h.g.split_tests]; exact hi
    refine (hq hg i he hR hl hr).trans_eq ?_
    congr 1
    ext x
    change aligns _ _ _ _ _ _ _ _ _ _ ↔ Trial.forces _ _ _ _ _ _
    unfold aligns Trial.forces
    simp only [Events.trial,Modification.lift,h.g.split_tests]

end Shell

end Coordinates

open Coordinates.Shell

def LocalExchange (ζ : ℝ) : Prop :=
  ∀ᶠ b : ℝ in atTop, ∃ p : Parameters,
    ∀ᶠ n : ℝ≥0 in atTop, ∀ e f : Experiment,
      e.Admissible ⌊(n:ℝ)^p.a*spatialWidth n⌋₊ ((n:ℝ)^(-p.a)*spatialWidth n) →
      f.Admissible ⌊(n:ℝ)^p.a*spatialWidth n⌋₊ ((n:ℝ)^(-p.a)*spatialWidth n) →
      Nonempty (Coordinates.Shell.Comparison p e f n (n^(1+ζ)) b)

end Response

end
end KPZ
