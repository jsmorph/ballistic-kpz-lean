module

public import KPZ.Response.AnnulusConstants

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Annulus

open Calibration Fields Comparison.Endpoint Comparison.Shape Comparison.Motion

open scoped ENNReal

def times (F : Coarse.Frame) :=
  insert F.low (insert F.top (insert F.u (insert F.v (Band.grid F.u F.v))))

theorem times_countable (F : Coarse.Frame) : (times F).Countable :=
  ((((Band.grid_countable _ _).insert _).insert _).insert _).insert _

variable {g : Ratio} {b m : ℕ} {η : ℝ} {d : Constants g b η} {r : ℕ → ℝ≥0}
    {N : ℝ≥0} {A L a : ℝ} {i x : ℤ}

structure Grid (d : Constants g b η) (r : ℕ → ℝ≥0) (m : ℕ) (N : ℝ≥0) where
  S : Set ℝ
  T : Fin m → Tile → Set Input
  countable : S.Countable
  initial : 0 ∈ S
  finish : (N:ℝ) ∈ S
  cut : ∀ k i, atCut r i k ∈ S
  marks : ∀ k z, times (frames d.Q (r k) z) ⊆ S
  tests : d.Tests r S T
  large : d.start ≤ r 0

theorem grid (d : Constants g b η) (m : ℕ) (N : ℝ≥0) (hr : Schedule g r)
    (h₀ : d.start ≤ r 0) : Nonempty (Grid d r m N) := by
  obtain ⟨S₀,hS₀,ht⟩ := d.tests m hr h₀
  let F := fun k z => times (frames d.Q (r k) z)
  let S := insert 0 (insert (N:ℝ) (S₀ ∪ Set.range (fun e : ℕ × ℤ => atCut r e.2 e.1) ∪
    ⋃ k, ⋃ z, F k z))
  have hc : S.Countable :=
    (((hS₀.union (Set.countable_range _)).union (Set.countable_iUnion fun _ =>
      Set.countable_iUnion fun _ => times_countable _)).insert _).insert _
  obtain ⟨T,hT⟩ := ht S (fun _ h => .inr (.inr (.inl (.inl h)))) hc
  refine ⟨S,T,hc,.inl rfl,.inr (.inl rfl),?_,?_,hT,h₀⟩
  · exact fun k i => .inr (.inr (.inl (.inr ⟨(k,i),rfl⟩)))
  exact fun k z _ h => .inr (.inr (.inr (Set.mem_iUnion₂.mpr ⟨k,z,h⟩)))

namespace Grid

variable (I : Grid d r m N)

def base := Band.cuts I.S
def extra (a : ℝ) := insert a I.base
def enlarged (a : ℝ) := Band.cuts (I.extra a)

theorem base_countable : I.base.Countable := Band.cuts_countable I.countable

theorem extra_countable (a : ℝ) : (I.extra a).Countable := I.base_countable.insert _

theorem first : 0 ∈ I.base := Band.subset_cuts _ I.initial

theorem last : (N:ℝ) ∈ I.base := Band.subset_cuts _ I.finish

theorem subset (a : ℝ) : I.base ⊆ I.enlarged a :=
  (Set.subset_insert _ _).trans (Band.subset_cuts _)

theorem timing (hi : (r (3*m+1):ℝ) ≤ i) (ha : (i:ℝ) ≤ a) (ha' : a ≤ i+1)
    (ht : a ≤ N) : Timing I.base (I.enlarged a) N r m i a :=
  ⟨I.first,I.last,I.subset a,Band.subset_cuts _ (Set.mem_insert _ _),hi,ha,ha',ht,
    fun k _ => Band.subset_cuts _ (I.cut k i)⟩

theorem ready (hg : Scales g r m A L) (hi : (r (3*m+1):ℝ) ≤ i) (ht : (i:ℝ) ≤ N)
    (x : ℤ) (j : Fin m) :
    (frame d.Q (r (target j)) i x).Ready I.base N := by
  let t := r (target j)
  let F := frame d.Q t i x
  have hh : times F ⊆ I.base := (I.marks (target j) (i,x)).trans (Band.subset_cuts _)
  have hr := hg.toSchedule
  have h₀ := zero_lt_one.trans_le (hr.large (target j))
  have hj := target_hi j
  have h₁ : g.K*(t:ℝ) ≤ i := by
    rw [← hr.next_coe]
    exact (NNReal.coe_le_coe.mpr (hr.mono (by omega : target j + 1 ≤ 3*m+1))).trans hi
  have hv := g.frame_inside d.Q t i x
  refine ⟨Nat.le_floor (by simpa [frame] using hg.width_le (target j)),frame_fits h₀ d.price,
    (sub_nonneg.mpr h₁).trans hv.1,hv.2.trans ((sub_le_self _ t.coe_nonneg).trans ht),
    le_add_of_nonneg_right t.coe_nonneg,le_rfl,I.first,I.last,hh (.inl rfl),
    hh (.inr (.inl rfl)),hh (.inr (.inr (.inl rfl))),hh (.inr (.inr (.inr (.inl rfl)))),?_⟩
  exact fun _ h => hh (.inr (.inr (.inr (.inr h))))

end Grid

end Annulus

end Coordinates

end Response

end
end KPZ
