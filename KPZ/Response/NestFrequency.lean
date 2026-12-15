module

public import KPZ.Response.NestRows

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
open KPZ.Response.Trials

variable {M : ℕ} {l : Fin M → ℕ} {d : ComparisonData}
    {S : Set ℝ} {k : ℝ} {c : Center} {W : Fin M → Set Tile}
    {U : ℕ → Fin M → Set Pair}

def rejected (U : ℕ → Fin M → Set Pair) (D : ℕ) (i : Fin M) :=
  ⋃ j : Fin D, U j.val i

theorem Rows.measurable_rejected (h : Rows l d S k c W U) (D : ℕ) (i : Fin M) :
    MeasurableSet (rejected U D i) :=
  MeasurableSet.iUnion fun _ => h.measurable _ _

theorem Rows.control (h : Rows l d S k c W U) {D : ℕ} {p : Pair} {i : Fin M}
    (hp : p ∉ rejected U D i) :
    Shell.Controlled S d.ε d.C d.p d.Z D (l i) (recenter c p.1) ∧
    Shell.Controlled S d.ε d.C d.p d.Z D (l i) (recenter c (fill (W i) p.1 p.2)) :=
  ⟨fun j hj => (h.pass j i p fun h' => hp (Set.mem_iUnion.mpr ⟨⟨j,hj⟩,h'⟩)).1,
    fun j hj => (h.pass j i p fun h' => hp (Set.mem_iUnion.mpr ⟨⟨j,hj⟩,h'⟩)).2⟩

def burden (U : ℕ → Fin M → Set Pair) (p : Pair) (D b : ℕ) :=
  ∑ j : Fin D, total (U (2*j.val+b)) p

theorem counted (U : ℕ → Fin M → Set Pair) (D : ℕ) (p : Pair) :
    total (rejected U D) p ≤ burden U p D 0 + burden U p D 1 := by
  have hi (i : Fin M) (hi : p ∈ rejected U D i) :
      ∃ j : Fin D, p ∈ U (2*j.val+0) i ∨ p ∈ U (2*j.val+1) i := by
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hi
    refine ⟨⟨j.val/2,by omega⟩,?_⟩
    dsimp only
    by_cases he : j.val = 2*(j.val/2)+0
    · exact .inl (by rw [← he]; exact hj)
    exact .inr (by rw [show 2*(j.val/2)+1 = j.val by omega]; exact hj)
  simp only [total,burden,Finset.card_filter]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin D)))
    (t := (Finset.univ : Finset (Fin M))),Finset.sum_comm
    (s := (Finset.univ : Finset (Fin D))) (t := (Finset.univ : Finset (Fin M))),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  split
  next h =>
    obtain ⟨j,hj⟩ := hi i h
    rw [← Finset.sum_add_distrib]
    apply le_trans _ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
    grind
  exact Nat.zero_le _

theorem Rows.exp_bound (h : Rows l d S k c W U) (hk : 0 < k)
    (hl : Function.Injective l) (D b : ℕ) (r : ℝ) :
    freshLaw.real {p | r ≤ k * Nest.burden U p D b} ≤ exp ((D:ℝ)-r) := by
  let v := fun i : Fin D => 2*i.val+b
  let f := fun i : Fin D => fun p => k*total (U (v i)) p
  have hs : Pairwise fun i j => Disjoint (padded c.2 (v i)) (padded c.2 (v j)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with he|he
    · exact padded_disjoint _ (by unfold v; omega)
    exact (padded_disjoint _ (by unfold v; omega)).symm
  have hf (i) : Local (padded c.2 (v i)) (f i) := by
    intro p q h₁ h₂
    have he : total (U (v i)) p = total (U (v i)) q := by
      unfold total
      congr 1
      exact Finset.filter_congr fun _ _ => iff_of_eq (h.scope _ _ h₁ h₂)
    exact congrArg (fun m : ℕ => k*m) he
  have hm (i) : Measurable (f i) :=
    measurable_const.mul ((measurable_of_countable fun m : ℕ => (m:ℝ)).comp
      (measurable_total (h.measurable _)))
  have hb (i p) : f i p ≤ k*M :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans_eq
      (by simp))) hk.le
  have hd (i : Fin D) : Function.Injective (distance l (v i)) := by
    intro a b he
    unfold distance at he
    exact hl (by omega)
  have hu := local_sum_tail hs hf hm hb
    (fun i => Shell.moment (hd i) hk (h.measurable _) (h.small _)) r
  simpa [f,v,Nest.burden,Finset.mul_sum] using hu

theorem Rows.many (h : Rows l d S k c W U) (hk : 0 < k)
    (hl : Function.Injective l) (D : ℕ) (r : ℝ) :
    freshLaw.real {p | (M:ℝ)*r < total (rejected U D) p} ≤
      2 * exp ((D:ℝ)-k*(M*r/2)) := by
  let t := k*(M*r/2)
  have hs : {p | (M:ℝ)*r < total (rejected U D) p} ⊆
      {p | t ≤ k * burden U p D 0} ∪ {p | t ≤ k * burden U p D 1} := by
    intro p hp
    change (M:ℝ)*r < total (rejected U D) p at hp
    by_contra h'
    simp only [Set.mem_union,Set.mem_ofPred_eq,t,not_or,not_le] at h'
    have h₁ := lt_of_mul_lt_mul_left h'.1 hk.le
    have h₂ := lt_of_mul_lt_mul_left h'.2 hk.le
    have hh : (total (rejected U D) p:ℝ) ≤ burden U p D 0 + (burden U p D 1:ℝ) :=
      by exact_mod_cast counted U D p
    linarith only [hp,h₁,h₂,hh]
  rw [two_mul]
  exact (measureReal_mono hs).trans ((measureReal_union_le _ _).trans
    (add_le_add (h.exp_bound hk hl D 0 t) (h.exp_bound hk hl D 1 t)))

end Nest

end Coordinates

end Response

end
end KPZ
