module

public import KPZ.Response.RelativeChange

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Shell

variable {D M B : ℕ} {N : ℝ≥0} {C k r : ℝ} {g : Grid D M} {E : Fin D → Fin M → Set Points}

def Grid.scope (g : Grid D M) (i : Fin M) :=
  g.rows i ∩ cylinder (2^(g.level i+1)) (g.window i).width

abbrev Grid.Actions (g : Grid D M) (C : ℝ) :=
  ∀ i, Modification (g.rows i) (g.scope i) C

def test (R : Fin M → Set Pair) (i : Fin M) := {p | (group p).2 ∈ R i}

def Tail (N : ℝ≥0) (g : Grid D M) (E : Fin D → Fin M → Set Points) (k : ℝ) :=
  ∀ j i, Rare N (E j i)ᶜ (share (g.distance j i) / fee k (g.distance j i))

namespace Events

variable (h : Events g E) (a : g.Actions C)

def trial (N : ℝ≥0) (B : ℕ) (i : Fin M) : Trial N C where
  window := g.window i
  change := (a i).lift N Set.inter_subset_left (g.rows_disjoint i)
  inner := g.inner E i
  outer := g.outer E i
  protect := g.protect E B i
  inner_measurable := h.inner_measurable i
  outer_measurable := h.outer_measurable i
  protect_measurable := h.protect_measurable B i
  invariant := h.inner_invariant le_rfl
  inner_fixed := (h.inner_fixed i).mono Set.inter_subset_left
  outer_fixed := h.outer_fixed i
  protect_fixed := h.protect_fixed B i

theorem spaced (N : ℝ≥0) (hb : g.depth < B) : Trial.Spaced (h.trial a N B) B := by
  intro i j hij
  exact ⟨g.nested_box hb hij,Set.inter_subset_right.trans (g.nested hb hij),
    h.inner_invariant (show i ≤ j by omega),
    fun _ _ he => h.protect_inner hij (he.mono Set.inter_subset_left)⟩

theorem intervals_rare (B : ℕ) (hk : 0 < k) (ht : Tail N g E k) :
    Rare N (Frequent 100 (fun i => (h.trial a N B i).intervals))ᶜ
      (exp ((D:ℝ)-k*M/100)) := by
  have he : (fun i => (h.trial a N B i).intervals) = all E :=
    funext (g.split_tests E)
  rw [he]
  exact frequency hk g.distance_injective
    (fun i j hij => regions_pairwise (show i.val ≠ j.val from fun e => hij (Fin.ext e)))
    h.measurable h.support ht

end Events

theorem Tail.protect (ht : Tail N g E k) (hk : 0 < k) (B : ℕ) (i : Fin M) :
    Rare N (g.protect E B i)ᶜ (2 * exp (-(k*B))) := by
  have h₀ (l) (hl : l ∈ Grid.previous B i) :
      B ≤ 2 * (g.distance (g.low i) l).natAbs + 1 := by
    have := (Finset.mem_filter.mp hl).2
    have := g.step l i
    simp only [Grid.distance,Grid.low]
    omega
  have h₁ (l) (hl : l ∈ Grid.previous B i) :
      B ≤ 2 * (g.distance (g.high i) l).natAbs + 1 := by
    have := (Finset.mem_filter.mp hl).2
    have := g.step l i
    simp only [Grid.distance,Grid.high]
    omega
  have h := (remote hk (g.distance_injective _) (ht _) h₀).union
    (remote hk (g.distance_injective _) (ht _) h₁)
  rw [two_mul]
  refine h.subset fun p hp => ?_
  by_contra hn
  exact hp fun l hl => ⟨Classical.byContradiction fun he => hn (.inl ⟨l,hl,he⟩),
    Classical.byContradiction fun he => hn (.inr ⟨l,hl,he⟩)⟩

theorem Events.rows (h : Events g E) (a : g.Actions C) {R : Fin M → Set Pair}
    (hm : ∀ i, MeasurableSet (R i)) (hl : ∀ i, Local (g.rows i) (fun u => u ∈ R i))
    (hf : ∀ i, freshLaw.real (R i)ᶜ ≤ exp (-k))
    (hk : 0 < k) (ht : Tail N g E k) (hb : 2 * exp (-(k*B)) ≤ exp (-k)/(1+C/r)) :
    Trial.Rows (h.trial a N B) g.rows (test R) r k where
  parity := g.rows_parity
  measurable i := (hm i).preimage (group_law N).measurable.snd
  test i p q he := by
    obtain ⟨_,_,h₁,h₂⟩ := he
    rw [compl_compl] at h₁ h₂
    exact iff_of_eq (hl i (u := (group p).2) (v := (group q).2) h₁ h₂)
  protect i := h.protect_rows B i
  change i _ _ he x := (a i).apply_reads he x
  fail i := ae_of_all _ fun _ => hf i
  spoil i := Filter.Eventually.mono (ht.protect hk B i) fun _ h => h.trans hb

end Shell

end Coordinates

end Response

end
end KPZ
