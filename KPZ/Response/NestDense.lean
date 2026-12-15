module

public import KPZ.Response.NestChain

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

variable {m K b r : ℕ} {L : Fin m → Layer} {M τ : ℝ≥0∞}

def column (m K r : ℕ) := Finset.univ.filter fun i : Fin m => i.val % K = r

def families (m K b r : ℕ) :=
  (column m K r).powerset.filter fun s => m / (K*b) < s.card

def danger (L : Fin m → Layer) (K b : ℕ) :=
  ⋃ r ∈ Finset.range K, ⋃ t ∈ families m K b r, chain L (t.sort (· ≤ ·)) Set.univ Set.univ

theorem danger_measurable (h : ∀ i, Controlled (L i) M τ) :
    MeasurableSet (danger L K b) := by
  unfold danger
  exact MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun t => MeasurableSet.iUnion fun _ =>
      chain_measurable h _ _ MeasurableSet.univ

theorem column_card (m K r : ℕ) : (column m K r).card ≤ m/K + 1 := by
  apply le_trans _ (Finset.card_range (m/K + 1)).le
  refine Finset.card_le_card_of_injOn (fun i => i.val / K)
    (fun i _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le))) ?_
  intro i hi j hj hij
  change i.val / K = j.val / K at hij
  have hmod := (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm
  apply Fin.ext
  exact (Nat.mod_add_div i.val K).symm.trans
    ((congrArg₂ (· + ·) hmod (congrArg (K * ·) hij)).trans (Nat.mod_add_div j.val K))

theorem dense {s : Finset (Fin m)} (hk : 0 < K) (hs : m < b*s.card) :
    ∃ r ∈ Finset.range K, ∃ t ∈ families m K b r, t ⊆ s := by
  by_contra! he
  have ht (r) (hr : r ∈ Finset.range K) :
      (s.filter fun i => i.val % K = r).card ≤ m / (K*b) := by
    by_contra! hn
    refine he r hr (s.filter fun i => i.val % K = r) ?_ (Finset.filter_subset _ _)
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun i hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩,hn⟩
  have hmaps : Set.MapsTo (fun i : Fin m => i.val % K) s (Finset.range K) :=
    fun i _ => Finset.mem_range.mpr (Nat.mod_lt _ hk)
  have h := (Finset.card_eq_sum_card_fiberwise hmaps).le.trans (Finset.sum_le_sum ht)
  rw [Finset.sum_const,Finset.card_range,smul_eq_mul] at h
  apply hs.not_ge
  calc b*s.card ≤ b*(K*(m/(K*b))) := Nat.mul_le_mul_left _ h
       _ = m/(K*b) * (K*b) := by ring
       _ ≤ m := Nat.div_mul_le_self _ _

theorem sparse (hk : 0 < K) {y : Input} (hy : y ∉ danger L K b)
    {s : Finset (Fin m)} {a : Fin m → Tile} (h : ∀ i ∈ s, root (L i) (a i) y)
    (hc : ∀ i ∈ s, ∀ j ∈ s, i.val + K ≤ j.val → child (L i) (a i) (L j) (a j) y) :
    b*s.card ≤ m := by
  by_contra! he
  obtain ⟨r,hr,t,ht,hts⟩ := dense hk he
  have ht' := Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1
  apply hy
  refine Set.mem_iUnion₂.mpr ⟨r,hr,Set.mem_iUnion₂.mpr ⟨t,ht,
    in_total t.sortedLT_sort (fun i hi => h i (hts ((Finset.mem_sort _).mp hi))) ?_⟩⟩
  intro i hi j hj hij
  rw [Finset.mem_sort] at hi hj
  exact hc i (hts hi) j (hts hj) (Nat.ModEq.add_le_of_lt
    ((Finset.mem_filter.mp (ht' hi)).2.trans (Finset.mem_filter.mp (ht' hj)).2.symm) hij)

end Nest

end Coordinates

end Response

end
end KPZ
