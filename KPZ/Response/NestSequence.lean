module

public import KPZ.Response.NestSelected
public import KPZ.Response.NestReduction

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Nest

open Coarse
open scoped ENNReal Classical

open Shell

variable {μ : Geometry.Modulus} {d : Bounds μ} {D ξ γ τ L ρ : ℝ} {u : Option ℝ}
    {M ε : ℝ≥0∞} {r R n N : ℝ≥0} {e : Experiment} {c : Center} {z : Tile}
    {T S : Set ℝ} {x : Input} {l : ℕ}
    {P m K : ℕ} {g : Grid P m}

open KPZ.Response.Trials

def combinedCuts {ι : Type} (U : ι → Set ℝ) (c : Center) (S : Set ℝ) :=
  (⋃ i, U i) ∪ Set.range ((↑) : ℤ → ℝ) ∪ insert c.2 ((fun s : ℝ => s+c.2) '' S)

theorem combined_countable {ι : Type} [Countable ι] {U : ι → Set ℝ}
    (h : ∀ i, (U i).Countable) (c : Center) (hS : S.Countable) :
    (combinedCuts U c S).Countable :=
  ((Set.countable_iUnion h).union (Set.countable_range _)).union ((hS.image _).insert _)

def Spacing (d : Bounds μ) (γ ξ : ℝ) (K : ℕ) :=
  ∀ l j : ℕ, j+K ≤ l → 8*(dyad j:ℝ) ≤ γ*(dyad l:ℝ) ∧
    4*spatialWidth (dyad j) ≤ spatialWidth (dyad l) ∧
    20*(d.H*beta (dyad j)) ≤ ξ*beta (dyad l)

theorem counted_failures {U V : Fin m → Set Input} {x : Input}
    (h : x ∈ Frequent 160 U)
    (hc : 160*(Finset.univ.filter fun i => x ∈ U i ∧ x ∈ V i).card ≤ m) :
    x ∈ Frequent 80 (fun i => (V i)ᶜ) := by
  have he : total (fun i => V i) x ≤ total (fun i => (U i)ᶜ) x +
      (Finset.univ.filter fun i => x ∈ U i ∧ x ∈ V i).card := by
    simp only [total,Finset.card_filter,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    grind
  simp only [Frequent,Set.mem_ofPred_eq,compl_compl] at h ⊢
  omega

theorem few (A : ∀ i, Screen d D ξ γ τ u M ε (dyad (g.level i)) N e)
    (hk : 0 < K) (hgap : Spacing d γ ξ K) (hg : γ ≤ 1/1000)
    (hn : n ≤ N) (he : Evidence e n N ρ L (c,recenter c x))
    (hw : ∀ i, 1 ≤ spatialWidth (dyad (g.level i))) (hL : ∀ i, L ≤ beta (dyad (g.level i)))
    (ht : ∀ i, 64*(dyad (g.level i):ℝ) ≤ c.2 ∧ 64*(dyad (g.level i):ℝ) ≤ N-c.2)
    (hq : ∀ q : ℚ, (q:ℝ) ∈ S)
    (hx : x ∉ danger (fun i => (A i).layer) K 160)
    (hr : x ∈ Frequent 160 (fun i => (A i).wins c
      (Band.cuts (combinedCuts (fun j => (A j).grid.S) c S)))) :
    (c,recenter c x) ∈ Frequent 80
      (fun i => (faults S e N (2^g.level i) D ξ u)ᶜ) := by
  let Y := combinedCuts (fun i => (A i).grid.S) c S
  let T := Band.cuts Y
  let U := fun i => (A i).wins c T
  let V := fun i => {y | (c,recenter c y) ∈ faults S e N (2^g.level i) D ξ u}
  let I := Finset.univ.filter fun i => x ∈ U i ∧ x ∈ V i
  have hc : c.2 ∈ T := Band.subset_cuts Y (.inr (.inl rfl))
  have hi (k : ℤ) : (k:ℝ) ∈ T := Band.subset_cuts Y (.inl (.inr ⟨k,rfl⟩))
  have hs (s) (h : s ∈ S) : s+c.2 ∈ T :=
    Band.subset_cuts Y (.inr (.inr (Set.mem_image_of_mem _ h)))
  have hA (i) (h : i ∈ I) : Selected (A i) c T x := by
    have h' : (A i).grid.S ⊆ T :=
      fun _ ha => Band.subset_cuts Y (.inl (.inl (Set.mem_iUnion.mpr ⟨i,ha⟩)))
    exact (A i).selected h' hc hi (ht i).1 (ht i).2 (hw i) (hL i) hn he
      (Finset.mem_filter.mp h).2.1
  have hI : 160*I.card ≤ m := by
    refine sparse hk hx (a := fun i => (A i).grid.pick c)
      (fun i h => (hA i h).first) ?_
    intro i hi j hj hij
    obtain ⟨h₁,h₂,h₃⟩ := hgap (g.level i) (g.level j) (by have := g.step i j; omega)
    exact (hA i hi).nested (hA j hj) hs hq (Finset.mem_filter.mp hi).2.2 hg h₁ h₂ h₃
  exact counted_failures (U := U) (V := V) hr hI

end Nest

end Coordinates

end Response

end
end KPZ
