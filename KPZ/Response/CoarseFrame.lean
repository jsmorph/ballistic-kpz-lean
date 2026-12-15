module

public import KPZ.Response.CoarseMeasurable
public import KPZ.Response.CoarseCount

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Coarse

open Band

variable {S : Set ℝ} {y : Input} {K N b ξ : ℝ} {J P : Problem N} {F G : Frame} {T : Set Input}

namespace Frame

def tiles (F : Frame) := rectangle F.u F.v F.B

def trim (F : Frame) (b : ℝ) : Frame := {F with v := F.u+b}

theorem trim_tiles (h : F.u + b ≤ F.v) : (F.trim b).tiles ⊆ F.tiles :=
  fun _ hi => ⟨hi.1,hi.2.1.trans_le (Int.ceil_mono h),hi.2.2⟩

theorem Ready.trim (h : F.Ready S N) (hb : 0 ≤ b) (hv : F.u+b ≤ F.v)
    (he : F.u+b ∈ S) (hg : Band.grid F.u (F.u+b) ⊆ S) :
    (F.trim b).Ready S N :=
  ⟨h.large,h.fits,h.lo,h.hi,le_add_of_nonneg_right hb,hv.trans h.width,
    h.initial,h.terminal,h.start,h.finish,h.first,he,hg⟩

theorem tile_times {m : ℤ} {x : ℤ} (h : (m,x) ∈ F.tiles) :
    F.u < (m:ℝ)+1 ∧ (m:ℝ) < F.v :=
  ⟨(Int.lt_floor_add_one _).trans_le (by gcongr; exact h.1),Int.lt_ceil.mp h.2.1⟩

theorem tile_link {a : Tile} (hf : F.Ready S N) (hg : G.Ready S N)
    (ht : F.t = G.t) (h₁ : 1 ≤ (F.t:ℝ)) (ha : a ∈ F.tiles) (hb : a ∈ G.tiles) :
    Linked F G := by
  obtain ⟨m,x⟩ := a
  obtain ⟨h₂,h₃⟩ := tile_times ha
  obtain ⟨h₄,h₅⟩ := tile_times hb
  have h₆ : (F.t:ℝ) = G.t := by rw [ht]
  exact ⟨by linarith [hf.width],by linarith [hg.width],
    fun hd => Finset.disjoint_left.mp hd (hf.fits ha.2.2) (hg.fits hb.2.2)⟩

end Frame

theorem Witness.trim {e : Ends} (h : Witness F S y K J e)
    (hb : F.u+b ≤ F.v) : Witness (F.trim b) S y K J e :=
  ⟨h.start,h.front,h.back,h.finish,h.budget,
    fun a ha hu hv => h.links a ha hu (hv.trans hb)⟩

theorem trim_event (hb : F.u+b ≤ F.v) :
    Event F S K J P ⊆ Event (F.trim b) S K J P := by
  rintro y ⟨e,f,he,hf,hn⟩
  exact ⟨e,f,he.trim hb,hf.trim hb,hn⟩

structure Test (F : Frame) (T : Set Input) (ξ : ℝ) : Prop where
  measurable : MeasurableSet T
  support : Depends F.tiles T
  fail : law.real Tᶜ ≤ ξ

theorem Test.inter {R : Set Input} (h : Test F T (ξ/2)) (hr : Test F R (ξ/2)) :
    Test F (T ∩ R) ξ := by
  refine ⟨h.measurable.inter hr.measurable,fun _ _ he =>
    and_congr (h.support he) (hr.support he),?_⟩
  rw [Set.compl_inter]
  exact (measureReal_union_le _ _).trans (by linarith [h.fail,hr.fail])

open scoped Classical ENNReal

variable {ι : Type} {s : Finset ι} {R : ι → Frame} {D : ℕ} {i : ι}

def neighbors (s : Finset ι) (R : ι → Frame) (i : ι) :=
  s.filter (fun j => Linked (R i) (R j))

def Packed (s : Finset ι) (R : ι → Frame) (D : ℕ) :=
  ∀ i ∈ s, (neighbors s R i).card ≤ D

def screened (R : ι → Frame) (S : Set ℝ) (K : ℝ) (J P : Problem N)
    (T : ι → Set Input) (i : ι) := Event (R i) S K J P ∩ T i

def outputs (R : ι → Frame) (b K : ℝ) (J P : Problem N) (i : ι) :=
  Output ((R i).trim b) K J P

theorem Packed.outputs_bound (h : Packed s R D)
    (hf : ∀ i ∈ s, ((R i).trim b).Ready S N)
    (ht : ∀ i ∈ s, ∀ j ∈ s, (R i).t = (R j).t)
    (hy : Sound S y) (K : ℝ) (J P : Problem N) :
    count s (outputs R b K J P) y ≤ D := by
  let A := points s (outputs R b K J P) y
  suffices ha : A.card ≤ D from Nat.cast_le.mpr ha
  rcases A.eq_empty_or_nonempty with ha|⟨i,hi⟩
  · simp [ha]
  obtain ⟨hi,he⟩ := Finset.mem_filter.mp hi
  apply (Finset.card_le_card _).trans (h i hi)
  intro j hj
  obtain ⟨hj,he'⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨hj,linked (F := (R i).trim b) (G := (R j).trim b)
    (hf i hi) (hf j hj) (ht i hi j hj) hy he he'⟩

theorem Packed.retained {z : Input} {K' : ℝ} {T T' : ι → Set Input}
    (h : Packed s R D) (hi : i ∈ s)
    (hf : ∀ i ∈ s, (R i).Ready S N)
    (ht : ∀ j ∈ s, (R i).t = (R j).t) (h₁ : 1 ≤ ((R i).t:ℝ))
    (hT : ∀ j ∈ s, Test (R j) (T' j) ξ) (hs : ∀ j ∈ s, T j ⊆ T' j)
    (he : Set.EqOn y z (R i).tilesᶜ)
    (hp : ∀ j ∈ s, y ∈ Event (R j) S K J P → z ∈ Event (R j) S K' J P) :
    count s (screened R S K J P T) y ≤ D + count s (screened R S K' J P T') z := by
  let A := points s (screened R S K J P T) y
  let B := points s (screened R S K' J P T') z
  have hh : A ⊆ neighbors s R i ∪ B := by
    intro j hj
    obtain ⟨hj,hE,hg⟩ := Finset.mem_filter.mp hj
    by_cases hl : Linked (R i) (R j)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj,hl⟩)
    have hd : (R j).tiles ⊆ (R i).tilesᶜ :=
      fun _ hq hr => hl (Frame.tile_link (hf i hi) (hf j hj) (ht j hj) h₁ hr hq)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨hj,hp j hj hE,((hT j hj).support (he.mono hd)).mp (hs j hj hg)⟩)
  have ha := (Finset.card_le_card hh).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (h i hi) _))
  simpa only [count,A,B,Nat.cast_add] using (Nat.cast_le (α := ℝ≥0∞)).mpr ha

end Coarse

end Coordinates

end Response

end
end KPZ
