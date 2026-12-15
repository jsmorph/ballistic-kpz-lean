module

public import KPZ.Response.ClockHarris
public import KPZ.Response.SparseBins
public import KPZ.Response.PoissonNBU

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

open ProbabilityBasics.BK

theorem Regular.coarser {x y : Input} (hx : Regular x) (hy : Regular y)
    {i : Tile} {m n : ℕ} (h : m ≤ n) (he : x i n ≤ y i n) : x i m ≤ y i m := by
  induction h with
  | refl => exact he
  | @step k _ ih =>
    apply ih
    rw [hx.merge k i,hy.merge k i]
    exact fun j => Nat.add_le_add (he (left j)) (he (right j))

namespace Rings

/-- A witness for each of two events can use disjoint subsets of the rings. -/
def pieces (D : Set (Input × Input)) : Set Input :=
  {y | ∃ p ∈ D, Regular p.1 ∧ Regular p.2 ∧ p.1 + p.2 ≤ y}

variable {D K : Set (Input × Input)}

def below (I : Finset BinIndex) (p q : Input × Input) : Prop :=
  ∀ j ∈ I, reading j p.1 ≤ reading j q.1 ∧ reading j p.2 ≤ reading j q.2

private theorem refined (I : Finset BinIndex) (hr : ∀ q ∈ K, Regular q.1 ∧ Regular q.2)
    (hd : ∀ p ∈ D, ∀ q ∈ K, ¬below I p q) :
    law (pieces D) ≤ (law.prod law) Kᶜ := by
  let n := I.sup (fun j => j.2.1)
  let J : Finset (Tile × Fin (2^n)) := I.image Prod.fst ×ˢ Finset.univ
  let f := fun (x : Input) (i : J) => x i.val.1 n i.val.2
  let g := Prod.map f f
  let U := {v | ∀ q ∈ K, ¬ v ≤ g q}
  have hu : IsUpperSet U := by
    intro u v huv h q hq hle
    exact h q hq (huv.trans hle)
  have hp : pieces D ⊆ f ⁻¹' sumUpper U := by
    rintro y ⟨p,hp,h₁,h₂,he⟩
    refine ⟨g p,?_,fun i => he i.val.1 n i.val.2⟩
    intro q hq hle
    apply hd p hp q hq
    intro j hj
    have hm : j.2.1 ≤ n := Finset.le_sup (f := fun j => j.2.1) hj
    let i := fun k : Fin (2^n) => (⟨(j.1,k),Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem _ hj,Finset.mem_univ _⟩⟩ : J)
    obtain ⟨hh₁,hh₂⟩ := hr q hq
    exact ⟨h₁.coarser hh₁ hm (fun k => hle.1 (i k)) j.2.2,
      h₂.coarser hh₂ hm (fun k => hle.2 (i k)) j.2.2⟩
  apply le_trans (measure_mono hp)
  have hm := restricted_counts n J
  rw [hm.measure_preimage (Set.to_countable (sumUpper U)).measurableSet.nullMeasurableSet]
  refine (measure_sumUpper_le _ (fun _ => DisjointRings.poisson_nbu (rate n)) hu).trans ?_
  rw [← (hm.prod hm).measure_preimage (Set.to_countable U).measurableSet.nullMeasurableSet]
  exact measure_mono fun p h hp => h p hp le_rfl

theorem compact_bound (hc : IsCompact K) (hr : ∀ q ∈ K, Regular q.1 ∧ Regular q.2)
    (hd : ∀ p ∈ D, ∀ q ∈ K, ¬ p ≤ q) :
    law (pieces D) ≤ (law.prod law) Kᶜ := by
  let F := fun I : Finset BinIndex => {p ∈ D | ∀ q ∈ K, ¬below I p q}
  have hm : Monotone (fun I => pieces (F I)) := by
    rintro I J hij y ⟨p,⟨hp,he⟩,h⟩
    exact ⟨p,⟨hp,fun q hq hb => he q hq (fun j hj => hb j (hij hj))⟩,h⟩
  have hs : pieces D ⊆ ⋃ I, pieces (F I) := by
    rintro y ⟨p,hp,h⟩
    let C := fun j => {q : Input × Input |
      reading j p.1 ≤ reading j q.1 ∧ reading j p.2 ≤ reading j q.2}
    have hC (j) : IsClosed (C j) :=
      (isClosed_le continuous_const ((reading_continuous j).comp continuous_fst)).inter
        (isClosed_le continuous_const ((reading_continuous j).comp continuous_snd))
    have hh : ∃ I : Finset BinIndex, ∀ q ∈ K, ¬below I p q := by
      by_contra! hn
      obtain ⟨q,hq,he⟩ := hc.inter_iInter_nonempty C hC fun I => by
        obtain ⟨q,hq,hb⟩ := hn I
        exact ⟨q,hq,Set.mem_biInter hb⟩
      have he' := Set.mem_iInter.mp he
      exact hd p hp q hq ⟨reading_le_iff.mp fun j => (he' j).1,
        reading_le_iff.mp fun j => (he' j).2⟩
    obtain ⟨I,hI⟩ := hh
    exact Set.mem_iUnion.mpr ⟨I,p,⟨hp,hI⟩,h⟩
  apply le_trans (measure_mono hs)
  rw [hm.measure_iUnion]
  exact iSup_le fun I => refined I hr (fun _ hp => hp.2)

end Rings

end Coordinates

end Response

end
end KPZ
