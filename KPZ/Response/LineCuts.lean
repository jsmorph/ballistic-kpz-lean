module

public import KPZ.Response.BandMark
public import KPZ.Response.AdditionExterior
public import KPZ.Response.Itinerary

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

structure Sound (S : Set ℝ) (y : Input) : Prop where
  reg : Regular y
  mesh : Mesh S y

variable {S : Set ℝ} {y z : Input} {a b c u v : ℝ} {B D : Box}
    {x : ℤ} {w f g : List Move}

theorem sound (hS : S.Countable) : ∀ᵐ y ∂law, Sound (Band.cuts S) y := by
  filter_upwards [regular,mesh_ae hS] with _ h h' using ⟨h,h'⟩

theorem confined (x : ℤ) (w : List Move) : ∀ᶠ B : Box in atTop, inside B x w := by
  filter_upwards [eventually_ge_atTop (window x w.length)] with B hB
  exact inside.of_visits fun _ h => h.mem (KPZ.Range.inside_of_prefix fun r s e =>
    hB (mem_window.mpr (by
      have := decision_bound x r
      rw [e,List.length_append]
      omega)))

theorem Sound.split (h : Sound S y) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hac : a ≤ c) (hcb : c ≤ b) (p : Segment (read y a b) x w) :
    ∃ f g, w = f++g ∧ Segment (read y a c) x f ∧ Segment (read y c b) (endpoint x f) g := by
  obtain ⟨B,hB,hp⟩ := ((confined x w).and p).exists
  rw [h.mesh.append ha hc hb hac hcb] at hp
  obtain ⟨f,g,rfl,hf,hg⟩ := hp.split
  exact ⟨f,g,rfl,hB.append.1.segment (h.reg.consistent _ _) hf,
    hB.append.2.segment (h.reg.consistent _ _) hg⟩

theorem Sound.cut (h : Sound S y) (ha : a ∈ S) (hb : b ∈ S)
    (hab : a ≤ b) (p : Segment (read y a b) x (f++g)) :
    ∃ c ∈ S, a ≤ c ∧ c ≤ b ∧ Segment (read y a c) x f ∧
      Segment (read y c b) (endpoint x f) g := by
  obtain ⟨B,hB,hp⟩ := ((confined x (f++g)).and p).exists
  obtain ⟨c,hc,hac,hcb,hf,hg⟩ := h.mesh.cut_path ha hb hab hp
  exact ⟨c,hc,hac,hcb,hB.append.1.segment (h.reg.consistent _ _) hf,
    hB.append.2.segment (h.reg.consistent _ _) hg⟩

theorem Sound.concat (h : Sound S y) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a ≤ b) (hbc : b ≤ c) (p : Segment (read y a b) x f)
    (q : Segment (read y b c) (endpoint x f) g) : Segment (read y a c) x (f++g) := by
  filter_upwards [p,q] with B hp hq
  rw [h.mesh.append ha hb hc hab hbc]
  exact hp.append hq

theorem Sound.empty (h : Sound S y) (x : ℤ) (ha : a ∈ S) :
    Segment (read y a a) x [] := by
  refine Eventually.of_forall fun B => ?_
  rw [h.mesh.empty ha]
  exact .nil _

def Adds (y z : Input) :=
  ∀ a b B, (read y a b B).Sublist (read z a b B)

structure Edit (S : Set ℝ) (u v : ℝ) (D : Box) (y z : Input) : Prop where
  old : Sound S y
  new : Sound S z
  add : Adds y z
  time : ∀ a ∈ S, ∀ b ∈ S, a ≤ b → b ≤ u ∨ v ≤ a → read y a b = read z a b
  space : ∀ B, Disjoint B D → ∀ a b, read y a b B = read z a b B

theorem edit {H : ℝ} (huv : u ≤ v) (hS : S.Countable)
    (d : Addition (rectangle u v D) (high u v D H)) :
    ∀ᵐ p ∂law.prod noiseLaw, Edit (Band.cuts S) u v D p.1 (d.act p) := by
  have hf : MeasurePreserving Prod.fst (law.prod noiseLaw) law := measurePreserving_fst
  have hr : ∀ᵐ y ∂ProbabilityTheory.cond law (high u v D H), Sound (Band.cuts S) y :=
    cond_absolutelyContinuous.ae_le (sound hS)
  filter_upwards [hf.quasiMeasurePreserving.ae (sound hS),d.localLaw.quasiMeasurePreserving.ae hr,
    d.ordered,d.high_exterior_ae huv (cuts_countable hS)] with p h₁ h₂ h₃ h₄
  refine ⟨h₁,h₂,h₃,?_,fun _ h => d.disjoint h p⟩
  intro a ha b hb hab ht
  rcases hab.eq_or_lt with rfl|hab
  · funext B
    rw [h₁.mesh.empty ha,h₂.mesh.empty ha]
  exact h₄ a ha b hb hab ht

theorem Edit.unchanged (h : Edit S u v D y z) (hp : Segment (read z a b) x w)
    (hd : ∀ i, visits x w i → i ∉ D) : Segment (read y a b) x w := by
  obtain ⟨B,hB,hp⟩ := ((confined x w).and hp).exists
  have hi : inside (B \ D) x w :=
    inside.of_visits fun _ hv => Finset.mem_sdiff.mpr ⟨hv.mem hB,hd _ hv⟩
  apply hi.segment (h.old.reg.consistent _ _)
  rw [h.space _ Finset.sdiff_disjoint,← h.new.reg.consistent a b _ B Finset.sdiff_subset]
  exact hi.restrict hp

end Coarse

end Coordinates

end Response

end
end KPZ
