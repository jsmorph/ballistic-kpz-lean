module

public import KPZ.ReferenceSpatial.Splice

@[expose] public section

namespace KPZ.ReferenceSpatial

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability Reference Set

variable {i j k l : ℤ} {n m r s t : ℕ} {a b c d p q u v x y h A B C D K M R : ℝ}
  {z z' : Environment}
open Response (walk)
variable {β : Rate}
open Comparison.Endpoint

abbrev Index (m : ℕ) := Lex (Fin (2*m+1) × Fin (2*m+1))

def time (p : Index m) : ℕ := (ofLex p).1.val
def column (p : Index m) : ℤ := ((ofLex p).2.val:ℤ) - m

theorem time_le (p : Index m) : time p ≤ 2*m := Nat.le_of_lt_succ (ofLex p).1.isLt

theorem time_mono {p q : Index m} (h : p < q) : time p ≤ time q := by
  rcases Prod.Lex.lt_iff.mp h with h|h
  · exact (Fin.lt_def.mp h).le
  · exact (congrArg Fin.val h.1).le

theorem column_ge (p : Index m) : -(m:ℤ) ≤ column p := by unfold column;omega

def hit (A B : ℝ) (p : Index m) (z : Environment) : Prop :=
  column p ≤ -(m:ℤ)+time p ∧
    B ≤ |(offset (2*m-time p) (column p):ℝ)| ∧
    -A ≤ Reference.point z (-m) (time p) (column p)

def first (A B : ℝ) (p : Index m) : Set Environment :=
  {z | hit A B p z ∧ ∀ q < p, ¬ hit A B q z}

def High (m : ℕ) (A B : ℝ) : Set Environment := ⋃ p : Index m, first A B p

theorem measurable_hit (A B : ℝ) (p : Index m) :
    MeasurableSet {z | hit A B p z} := by
  by_cases h : column p ≤ -(m:ℤ)+time p ∧ B ≤ |(offset (2*m-time p) (column p):ℝ)|
  · simp only [hit,h.1,h.2,true_and]
    exact (isClosed_le continuous_const (continuous_point _ _ _)).measurableSet
  simp only [hit,← and_assoc,h,false_and]
  exact MeasurableSet.empty

theorem measurable_first (A B : ℝ) (p : Index m) : MeasurableSet (first A B p) := by
  have he : first A B p = {z | hit A B p z} ∩ ⋂ q < p, {z | hit A B q z}ᶜ := by
    ext; simp [first]
  rw [he]
  exact (measurable_hit _ _ _).inter (MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => (measurable_hit _ _ _).compl)

theorem disjoint_first (m : ℕ) (A B : ℝ) :
    Pairwise (fun p q : Index m => Disjoint (first A B p) (first A B q)) := by
  intro p q hpq
  apply disjoint_left.mpr
  intro z hp hq
  rcases lt_or_gt_of_ne hpq with h|h
  · exact hq.2 _ h hp.1
  exact hp.2 _ h hq.1

theorem first_splice {p : Index m} (hp : z ∈ first A B p) (z' : Environment) :
    splice (time p) z z' ∈ first A B p := by
  have he (q : Index m) (h : time q ≤ time p) :
      hit A B q (splice (time p) z z') ↔ hit A B q z := by
    rw [hit,hit,point_prefix z z' h]
  exact ⟨(he p le_rfl).mpr hp.1,fun q hq => mt (he q (time_mono hq)).mp (hp.2 q hq)⟩

theorem high_of_hit {p : Index m} (hp : hit A B p z) : z ∈ High m A B := by
  classical
  let S := Finset.univ.filter (fun q : Index m => hit A B q z)
  have hs : S.Nonempty := ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩⟩
  refine mem_iUnion.mpr ⟨S.min' hs,(Finset.mem_filter.mp (S.min'_mem hs)).2,?_⟩
  intro q hq hh
  exact hq.not_ge (S.min'_le q (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩))

theorem high_of_point (ht : t ≤ 2*m) (hj : -(m:ℤ) ≤ j) (hj' : j ≤ -(m:ℤ)+t)
    (he : B ≤ |(offset (2*m-t) j:ℝ)|) (hh : -A ≤ Reference.point z (-m) t j) :
    z ∈ High m A B := by
  let p : Index m := toLex (⟨t,by omega⟩,⟨(j+m).toNat,by omega⟩)
  apply high_of_hit (p := p)
  have hc : column p = j := by
    change (((j+m).toNat:ℤ)-m) = _
    omega
  rw [hit,hc]
  exact ⟨hj',he,hh⟩

end
end KPZ.ReferenceSpatial
