module

public import KPZ.PressureBlocks.Attachment
public import KPZ.PressureBlocks.Mass

@[expose] public section

namespace KPZ.PressureBlocks

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Barrier
open scoped Witness

def crossing (S U : Set ℤ) (a : ℝ) : Set Rows :=
  {r | ∃ m k, Visit r S U m k ∧ speed*m-k < a}

def direct (S U : Set ℤ) (a : ℝ) : Set Rows :=
  {r | ∃ x ∈ S, ∃ y ∈ U, ∃ k : ℕ, Leg r.flatten x y k ∧ speed*r.length-k < a}

def block (h n : ℕ) (S : Set ℤ) := Set.Icc h (h+n) ×ˢ S

def level (h : ℕ) (S : Set ℤ) := {h} ×ˢ S

variable {n m h l k H : ℕ} {ω : Sample H} {D : Box} {r t : Rows} {S U : Set ℤ} {a : ℝ}

theorem part_slab (hh : h+n ≤ H) (hl : l+k ≤ n) (ω : Sample H) (D : Box) :
    slab (h+l) (h+l+k) ω D = (((slices (part h n ω) D).drop l).take k).flatten := by
  rw [slab,collapse,Nat.add_sub_cancel_left,← slices_part hl]
  have he : part l k (part h n ω) = part (h+l) k ω := by
    funext i
    rw [part_apply hl,part_apply hh,part_apply (by omega)]
    simp [Nat.add_assoc]
  rw [he]

theorem crossing_link (hh : h+n ≤ H) (ω : Sample H) (D : Box)
    (hv : slices (part h n ω) D ∈ crossing S U a) :
    ω ∈ link (block h n S) (block h n U) a := by
  obtain ⟨m,k,⟨t,⟨p,q,hp⟩,rfl,x,hx,y,hy,hl⟩,he⟩ := hv
  have h₁ : p.length+t.length ≤ n := by
    have h₂ := congrArg List.length hp
    rw [slices_length,List.length_append,List.length_append] at h₂
    omega
  refine ⟨(h+p.length,x),⟨⟨by simp,by simpa using (show p.length ≤ n by omega)⟩,hx⟩,
    (h+p.length+t.length,y),⟨⟨by simp;omega,by simp;omega⟩,hy⟩,
    by simp,D,k,?_,?_⟩
  · rw [part_slab hh h₁,← hp]
    simpa
  simp only [Nat.add_sub_cancel_left,NNReal.coe_natCast]
  exact he

theorem crossing_prob (hh : h+n ≤ H) (D : Box) (S U : Set ℤ) (a : ℝ) :
    (law D n).real (crossing S U a) ≤
      (grid 1 H).real (link (block h n S) (block h n U) a) := by
  have hp := (grid_slices 1 n D).comp (part_grid 1 hh)
  rw [law,← hp.measureReal_preimage MeasurableSet.of_discrete.nullMeasurableSet]
  exact measureReal_mono (fun ω hω => crossing_link hh ω D hω) (measure_ne_top _ _)

theorem direct_link (ω : Sample n) (D : Box) (hv : slices ω D ∈ direct S U a) :
    ω ∈ link (level 0 S) (level n U) a := by
  obtain ⟨x,hx,y,hy,k,hl,hk⟩ := hv
  rw [slices_length] at hk
  refine ⟨(0,x),⟨rfl,hx⟩,(n,y),⟨rfl,hy⟩,Nat.zero_le _,D,k,?_,?_⟩
  · simpa only [slab,Nat.sub_zero,part_self,collapse] using hl
  simpa only [Nat.sub_zero,NNReal.coe_natCast]

theorem direct_prob (n : ℕ) (D : Box) (S U : Set ℤ) (a : ℝ) :
    (law D n).real (direct S U a) ≤ (grid 1 n).real (link (level 0 S) (level n U) a) := by
  rw [law,← (grid_slices 1 n D).measureReal_preimage MeasurableSet.of_discrete.nullMeasurableSet]
  exact measureReal_mono (fun ω hω => direct_link ω D hω) (measure_ne_top _ _)

def offers (t : ℝ≥0) (S U : Set ℤ) (a : ℝ) : Set Slice :=
  {ξ | ∃ x ∈ S, ∃ y ∈ U, ξ ∈ offer t x y a}

theorem offers_measurable (t : ℝ≥0) (S U : Set ℤ) (a : ℝ) :
    MeasurableSet (offers t S U a) := by
  simp only [offers,Set.ofPred_exists,Set.ofPred_and]
  exact MeasurableSet.iUnion fun x => (MeasurableSet.const _).inter
    (MeasurableSet.iUnion fun y => (MeasurableSet.const _).inter (offer_measurable _ _ _ _))

theorem level_offer (hl : l ≤ k) (hk : k ≤ H) (S U : Set ℤ) (a : ℝ) :
    (grid 1 H).real (link (level l S) (level k U) a) =
      (clocks (k-l:ℕ)).real (offers (k-l:ℕ) S U a) := by
  have he : link (n := H) (level l S) (level k U) a =
      slab l k ⁻¹' offers (k-l:ℕ) S U a := by
    ext ω
    constructor
    · rintro ⟨⟨l',x⟩,⟨hl',hx⟩,⟨k',y⟩,⟨hk',hy⟩,_,h⟩
      obtain rfl : l'=l := hl'
      obtain rfl : k'=k := hk'
      exact ⟨x,hx,y,hy,h⟩
    rintro ⟨x,hx,y,hy,h⟩
    exact ⟨(l,x),⟨rfl,hx⟩,(k,y),⟨rfl,hy⟩,hl,h⟩
  rw [he]
  exact (slab_law hl hk).measureReal_preimage (offers_measurable _ _ _ _).nullMeasurableSet

theorem link_mono {A B A' B' : Set Node} {r s : ℝ} (ha : A ⊆ A') (hb : B ⊆ B')
    (hr : r ≤ s) : link (n := n) A B r ⊆ link A' B' s := by
  rintro ω ⟨a,h₁,b,h₂,ht,D,k,hl,hk⟩
  exact ⟨a,ha h₁,b,hb h₂,ht,D,k,hl,hk.trans_le hr⟩

theorem direct_offer (n : ℕ) (D : Box) (S U : Set ℤ) (a : ℝ) :
    (law D n).real (direct S U a) ≤ (clocks n).real (offers n S U a) := by
  apply (direct_prob n D S U a).trans
  rw [level_offer (Nat.zero_le _) le_rfl,Nat.sub_zero]

end
end KPZ.PressureBlocks
