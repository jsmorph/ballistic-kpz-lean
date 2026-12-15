module

public import KPZ.Response.NestShift
public import KPZ.Response.ShellZones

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

/-- At a fractional time shift each relative unit interval meets at
most two absolute unit intervals. -/
def padded (a : ℝ) (j : ℕ) : Set Tile :=
  {p | ∃ i ∈ region j, ⌊a⌋+i.1 ≤ p.1 ∧ p.1 ≤ ⌊a⌋+i.1+1}

variable {c : Center} {j k : ℕ} {y z : Input}

theorem padded_disjoint (a : ℝ) (h : j+2 ≤ k) : Disjoint (padded a j) (padded a k) := by
  apply Set.disjoint_left.mpr
  rintro p ⟨i,hi,h₁,h₂⟩ ⟨m,hm,h₃,h₄⟩
  have hb := region_mono le_rfl hi
  apply Set.disjoint_left.mp (region_disjoint (show j+1 < k by omega)) _ hm
  have hp : 0 < 2^j := by positivity
  simp only [Shell.band,Set.mem_ofPred_eq,pow_succ] at hb ⊢
  omega

theorem recenter_eq (h : Set.EqOn y z (padded c.2 j)) :
    Set.EqOn (recenter c y) (recenter c z) (region j) := by
  intro i hi
  funext n l
  simp only [recenter,observe,timeShift,Annulus.around,spaceMap,timeline,relabel]
  apply congrArg List.length
  apply congrArg (List.map _)
  refine local_read ?_
  intro m hm hn x _
  apply h
  refine ⟨i,hi,?_,?_⟩
  · apply le_trans _ hm
    rw [Int.le_floor,Int.cast_add,add_comm]
    exact add_le_add (by
      simpa [bin] using (date_mono i.1 n).monotone (Nat.zero_le l.val)) (Int.floor_le _)
  · have ht := (Int.lt_ceil).mp hn
    have he := (date_mono i.1 n).monotone l.isLt
    rw [date_end] at he
    have hv : m < ⌊c.2⌋+i.1+2 := by
      rw [← Int.cast_lt (R := ℝ)]
      push_cast
      simp only [bin] at ht
      linarith only [ht,he,Int.lt_floor_add_one c.2]
    omega

theorem fill_law (W : Set Tile) :
    MeasurePreserving (fun p : Pair => fill W p.1 p.2) freshLaw law :=
  measurePreserving_fst.comp (swap_law W)

theorem padded_test {A : Set Input} (hA : Depends (region j) A) (hm : MeasurableSet A)
    (c : Center) (W : Set Tile) :
    ∃ U : Set Pair, MeasurableSet U ∧ Local (padded c.2 j) (fun p => p ∈ U) ∧
      freshLaw.real U ≤ 2*law.real A ∧
      ∀ p ∉ U, recenter c p.1 ∉ A ∧ recenter c (fill W p.1 p.2) ∉ A := by
  let old := fun p : Pair => recenter c p.1
  let new := fun p : Pair => recenter c (fill W p.1 p.2)
  have ho : MeasurePreserving old freshLaw law := (recenter_law c).comp measurePreserving_fst
  have hn : MeasurePreserving new freshLaw law := (recenter_law c).comp (fill_law W)
  refine ⟨old ⁻¹' A ∪ new ⁻¹' A,(hm.preimage ho.measurable).union (hm.preimage hn.measurable),
    ?_,?_,fun _ h => not_or.mp h⟩
  · intro p q h₁ h₂
    have h₃ : Set.EqOn (fill W p.1 p.2) (fill W q.1 q.2) (padded c.2 j) :=
      fun i hi => by simp only [fill,h₁ hi,h₂ hi]
    exact propext (or_congr (hA (recenter_eq h₁)) (hA (recenter_eq h₃)))
  apply (measureReal_union_le _ _).trans
  rw [ho.measureReal_preimage hm.nullMeasurableSet,hn.measureReal_preimage hm.nullMeasurableSet,
    two_mul]

end Nest

end Coordinates

end Response

end
end KPZ
