module

public import KPZ.Barrier.Continuous.Basic
public import KPZ.HeightMoments.Minimum

@[expose] public section

namespace KPZ.Barrier.RealTime

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open Intervals HeightMoments Set Real
noncomputable section

variable {t τ : ℝ≥0} {n : ℕ} {S U : Set ℤ} {ξ : Timeline} {ω : Sample n}
  {D : Box} {x y : ℤ} {p : List ℕ} {r s R : ℝ}

open Response

variable {w : List Move}

private theorem inside_word (h : Ordered t ξ) (hy : y ∈ D) (hw : Reads (ξ (0,t) D) x y p w) :
    inside D x w :=
  word_inside hw.1 (fun _ hi => Barrier.in_view (h.consistent _ (cut_end _)) hi)
    (hw.2.1.symm ▸ hy)

private theorem observation (h : Ordered t ξ) (hy : y ∈ D)
    (hw : Reads (ξ (0,t) D) x y p w) {u : ℝ} (hu : u ∈ cuts t) :
    ∃ a b, w = a++b ∧ Segment (ξ (0,u)) x a ∧ (score a:ℝ) = ledger ξ D p u := by
  obtain ⟨a,b,he,ha,hs⟩ := hw.2.2 _ _ (h.append hu (cut_end _) (cuts_sub _ hu).2 D)
  have hi := inside_word h hy hw
  rw [he] at hi
  exact ⟨a,b,he,(word_inside ha (fun _ hz => Barrier.in_view (h.consistent _ hu) hz)
    hi.cut).segment (h.consistent _ hu) ha,hs⟩

private theorem finite_words (h : Ordered t ξ) (hd : FiniteDepth (ξ (0,t)) x) :
    {w | Segment (ξ (0,t)) x w}.Finite := by
  obtain ⟨N,hN⟩ := hd
  apply (Exposure.finite_paths (ξ (0,t) (window 0 (N+x.natAbs))) x).subset
  intro w hw
  have hs : Segment (ξ (0,t)) x w := hw
  obtain ⟨B,hB⟩ := hs.exists
  have he := hB.le_depth.trans (hN B)
  refine hs.at_box (h.consistent _ (cut_end _)) (Response.inside.of_length ?_)
  intro z hz
  rw [mem_window] at hz ⊢
  omega

def costs (t : ℝ≥0) (S U : Set ℤ) (ξ : Timeline) :=
  {r | ∃ D p, Connection t S U ξ D p ∧ r = sSup (boundaryCosts t (ledger ξ D p))}

theorem finite_costs (h : Ordered t ξ) (hd : ∀ x, FiniteDepth (ξ (0,t)) x)
    (hS : S.Finite) (U : Set ℤ) : (costs t S U ξ).Finite := by
  let V := fun (x : ℤ) (w : List Move) =>
    {r | ∃ D p y, y ∈ D ∧ Reads (ξ (0,t) D) x y p w ∧
      r = sSup (boundaryCosts t (ledger ξ D p))}
  have hf (x : ℤ) (w : List Move) : (V x w).Subsingleton := by
    rintro _ ⟨D,p,y,hy,hw,rfl⟩ _ ⟨E,q,z,hz,hw',rfl⟩
    rw [← (extend_spec (h.monotone _ _)).suprema.2,← (extend_spec (h.monotone _ _)).suprema.2]
    apply congrArg sSup
    apply same_portions
    intro u hu
    obtain ⟨a,b,he,ha,hs⟩ := observation h hy hw hu
    obtain ⟨a',b',he',ha',hs'⟩ := observation h hz hw' hu
    rw [← hs,← hs',segment_prefix_unique ha ha' (he.symm.trans he')]
  apply (hS.biUnion (t := fun x => ⋃ w ∈ {w | Segment (ξ (0,t)) x w}, V x w)
    (fun x _ => (finite_words h (hd x)).biUnion (fun w _ => (hf x w).finite))).subset
  rintro _ ⟨D,p,⟨x,hx,y,_,hy,hp⟩,rfl⟩
  obtain ⟨w,hw⟩ := hp.reads
  refine mem_iUnion₂.mpr ⟨x,hx,mem_iUnion₂.mpr ⟨w,?_,D,p,y,hy,hw,rfl⟩⟩
  exact (inside_word h hy hw).segment (h.consistent _ (cut_end _)) hw.1

theorem minimum (h : Ordered t ξ) (hd : ∀ x, FiniteDepth (ξ (0,t)) x)
    (hS : S.Finite) (U : Set ℤ) :
    IsLeast (insert (speed*t) (costs t S U ξ)) (clipped t S U ξ) := by
  have hf := (finite_costs h hd hS U).insert (speed*t)
  obtain ⟨r,hr,hmin⟩ := hf.toFinset.exists_min_image id
    ⟨_,hf.mem_toFinset.mpr (mem_insert _ _)⟩
  have hm : IsLeast (insert (speed*t) (costs t S U ξ)) r :=
    ⟨hf.mem_toFinset.mp hr,fun _ hz => hmin _ (hf.mem_toFinset.mpr hz)⟩
  have h₀ : r ≤ speed*t := hm.2 (mem_insert _ _)
  suffices clipped t S U ξ = r by exact this.symm ▸ hm
  apply le_antisymm
  · rcases hm.1 with he|⟨D,p,hp,rfl⟩
    · exact (clipped_le _ _ _ _).trans_eq he.symm
    rw [← (extend_spec (h.monotone D p)).suprema.2]
    exact PassageAt.bound ⟨D,p,hp,under_iff.mpr (h.lub D p).1⟩
  apply le_csInf
  · exact ⟨_,mul_nonneg speed_pos.le t.coe_nonneg,Or.inl le_rfl⟩
  rintro _ ⟨_,hu|⟨D,p,hp,hu⟩⟩
  · exact h₀.trans hu
  exact (hm.2 (mem_insert_of_mem _ ⟨D,p,hp,(extend_spec (h.monotone D p)).suprema.2⟩)).trans
    ((h.lub D p).2 (under_iff.mp hu))

theorem minimum_maximal_cost (t : ℝ≥0) :
    ∀ᵐ ξ ∂process, ∀ S U : Set ℤ, S.Finite →
      IsLeast (insert (speed*t) (costs t S U ξ)) (clipped t S U ξ) := by
  filter_upwards [ordered t,(initial_law t).quasiMeasurePreserving.ae (finite_depth t)]
    with ξ h hd S U hS using minimum h hd hS U

end

end KPZ.Barrier.RealTime
