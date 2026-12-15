module

public import KPZ.Response.TrimEdit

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

variable {S : Set ℝ} {y z : Input} {x c : ℤ} {u v a b H L M : ℝ}
    {w : List Move} {t : ℝ≥0} {D : Box}

def values (S : Set ℝ) (y : Input) (u v : ℝ) (D : Box) :=
  {V | ∃ a ∈ S, ∃ b ∈ S, u ≤ a ∧ a ≤ b ∧ b ≤ v ∧
    ∃ x ∈ D, ∃ w, Segment (read y a b) x w ∧ endpoint x w ∈ D ∧ earned a b w = V}

def value (S : Set ℝ) (y : Input) (u v : ℝ) (D : Box) := sSup (values S y u v D)

theorem Bound.le (h : Bound S y u v D L) (hm : M ∈ values S y u v D) : M ≤ L := by
  obtain ⟨a,ha,b,hb,h₁,h₂,h₃,x,hx,w,hp,he,rfl⟩ := hm
  exact h a ha b hb h₁ h₂ h₃ x hx w hp he

theorem Bound.value (h : Bound S y u v D L) : Bound S y u v D (Coarse.value S y u v D) := by
  intro a ha b hb h₁ h₂ h₃ x hx w hp he
  exact le_csSup (s := values S y u v D) ⟨L,fun _ => h.le⟩
    ⟨a,ha,b,hb,h₁,h₂,h₃,x,hx,w,hp,he,rfl⟩

theorem Control.cap_core (h : Control S y z t c u v L) :
    Bound S z u v (core t c) L :=
  fun _ ha _ hb h₁ h₂ h₃ _ hx _ hp he => (h.excursion ha hb h₁ h₂ h₃ hx hp he).1

theorem high_value (h : z ∈ high u v (Band.inner t c) H)
    (hz : Regular z) (hg : Band.grid u v ⊆ S) (huv : u ≤ v) (hm : M < H) :
    ∃ V ∈ values S z u v (core t c), M ≤ V := by
  obtain ⟨a,b,h₁,x,w,hp,hx,he,hs⟩ := high_iff.mp h M hm
  let B := Band.inner t c
  have h₀ : Path (read z (project u v a) (project u v b) B) x w := hp
  have hc := hz.consistent (project u v a) (project u v b)
  have hi := Force.confined B (by rwa [hc B B (Finset.Subset.refl _)]) he
  refine ⟨_,⟨_,hg ⟨a,rfl⟩,_,hg ⟨b,rfl⟩,le_max_left _ _,h₁,
    max_le huv (min_le_left _ _),x,inner_core _ _ hx,w,
    hi.segment hc h₀,inner_core _ _ he,rfl⟩,?_⟩
  unfold earned
  linarith

theorem Control.value_range (h : Control S y z t c u v L)
    (hh : z ∈ high u v (Band.inner t c) H) (hg : Band.grid u v ⊆ S) (huv : u ≤ v) :
    H ≤ value S z u v (core t c) ∧ value S z u v (core t c) ≤ L := by
  have hr {M} (hm : M < H) := high_value hh h.edit.new.reg hg huv hm
  obtain ⟨V,hv,_⟩ := hr (sub_lt_self _ zero_lt_one)
  refine ⟨?_,csSup_le ⟨V,hv⟩ (fun _ => h.cap_core.le)⟩
  by_contra! hn
  obtain ⟨M,hm,hm'⟩ := exists_between hn
  obtain ⟨V,hv,he⟩ := hr hm'
  exact hm.not_ge (he.trans (h.cap_core.value.le hv))

theorem Control.near_value (h : Control S y z t c u v L)
    (hh : z ∈ high u v (Band.inner t c) H) (hg : Band.grid u v ⊆ S) (huv : u ≤ v)
    (hm : 0 ≤ M) (hm' : M < value S z u v (core t c)) :
    ∃ a ∈ S, ∃ b ∈ S, u ≤ a ∧ a ≤ b ∧ b ≤ v ∧
      ∃ x ∈ core t c, ∃ w, Segment (read z a b) x w ∧ endpoint x w ∈ core t c ∧
        inside (outer t c) x w ∧ M ≤ earned a b w := by
  obtain ⟨_,hv,_⟩ := high_value hh h.edit.new.reg hg huv (sub_lt_self _ zero_lt_one)
  obtain ⟨V,⟨a,ha,b,hb,h₁,h₂,h₃,x,hx,w,hp,he,rfl⟩,hm'⟩ :=
    exists_lt_of_lt_csSup ⟨_,hv⟩ hm'
  exact ⟨a,ha,b,hb,h₁,h₂,h₃,x,hx,w,hp,he,
    (h.excursion ha hb h₁ h₂ h₃ hx hp he).2 (hm.trans hm'.le),hm'.le⟩

end Coarse

end Coordinates

end Response

end
end KPZ
