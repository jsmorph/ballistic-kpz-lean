module

public import KPZ.Response.SharedRing
public import KPZ.Response.BandForcing

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Band

variable {y x z : Input} {B E D : Box} {u v a b c d p q H : ℝ}

theorem gain_high (hy : Regular y) (ha : u ≤ a) (hab : a ≤ b) (hb : b ≤ v)
    (h : read y a b B ∈ gain B (speed*(b-a)+H)) :
    y ∈ high u v B H := by
  rw [high_iff]
  intro M hm
  let ε := (H-M)/(2*speed)
  have hv := speed_pos
  have hε : 0 < ε := div_pos (sub_pos.mpr hm) (by positivity)
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (sub_lt_self a hε)
  obtain ⟨s,hs,hs'⟩ := exists_rat_btwn (lt_add_of_pos_right b hε)
  have h₁ : project u v r ≤ a := max_le ha ((min_le_right _ _).trans hr'.le)
  have h₂ : b ≤ project u v s := (le_min hb hs.le).trans (le_max_right _ _)
  have h₃ : a-ε ≤ project u v r :=
    (le_min ((sub_le_self _ hε.le).trans (hab.trans hb)) hr.le).trans (le_max_right _ _)
  have h₄ : project u v s ≤ b+ε :=
    max_le ((ha.trans hab).trans (le_add_of_nonneg_right hε.le)) ((min_le_right _ _).trans hs'.le)
  have ht : speed*(project u v s - project u v r) + M ≤ speed*(b-a)+H := by
    have he : 2*speed*ε = H-M := mul_div_cancel₀ _ (by positivity)
    linarith only [he,mul_le_mul_of_nonneg_left h₃ hv.le,mul_le_mul_of_nonneg_left h₄ hv.le]
  exact ⟨r,s,h₁.trans (hab.trans h₂),gain_antitone _ ht (gain_closed (hy.read_mono h₁ hab h₂ B) h)⟩

theorem common.impossible (h : common u v D H y) (hB : B ⊆ D) (hE : E ⊆ D)
    (hx : Regular x) (hz : Regular z) (he : x+z = y)
    (h₁ : x ∈ high u v B H) (h₂ : z ∈ high u v E H) : False := by
  apply h B hB E hE
  exact Set.mem_iInter.mpr fun n =>
    ⟨(x,z),⟨Set.mem_iInter.mp h₁ n,Set.mem_iInter.mp h₂ n⟩,hx,hz,he.le⟩

theorem common.ordered (h : common u v D H y) (hy : Regular y) (hB : B ⊆ D) (hE : E ⊆ D)
    (ha : u ≤ a) (hab : a ≤ b) (hb : b ≤ v) (hc : u ≤ c) (hcd : c ≤ d) (hd : d ≤ v)
    (h₁ : read y a b B ∈ gain B (speed*(b-a)+H))
    (h₂ : read y c d E ∈ gain E (speed*(d-c)+H)) : c < b := by
  by_contra! hbc
  obtain ⟨x,z,hx,hz,he,hf,hg⟩ := Rings.split_time hy b
  exact h.impossible hB hE hx hz he
    (gain_high hx ha hab hb (by rwa [hf _ _ le_rfl])) (gain_high hz hc hcd hd (by rwa [hg _ _ hbc]))

theorem common.overlap (h : common u v D H y) (hy : Regular y) (hB : B ⊆ D) (hE : E ⊆ D)
    (ha : u ≤ a) (hab : a ≤ b) (hb : b ≤ v) (hc : u ≤ c) (hcd : c ≤ d) (hd : d ≤ v)
    (h₁ : read y a b B ∈ gain B (speed*(b-a)+H))
    (h₂ : read y c d E ∈ gain E (speed*(d-c)+H)) : max a c < min b d := by
  have hs : a < b := h.ordered hy hB hB ha hab hb ha hab hb h₁ h₁
  have ht : c < d := h.ordered hy hE hE hc hcd hd hc hcd hd h₂ h₂
  exact max_lt (lt_min hs (h.ordered hy hE hB hc hcd hd ha hab hb h₂ h₁))
    (lt_min (h.ordered hy hB hE ha hab hb hc hcd hd h₁ h₂) ht)

theorem common.no_split (h : common u v D H y) (hy : Regular y) (hB : B ⊆ D)
    (ha : u ≤ a) (hb : b ≤ v) (hc : u ≤ c) (hd : d ≤ v)
    (hp : p = max a c) (hq : q = min b d) (hpq : p ≤ q)
    {r s : History} (hs : Rings.Separate (read y p q B) r s)
    (h₁ : read y a p B ++ r ++ read y q b B ∈ gain B (speed*(b-a)+H))
    (h₂ : read y c p B ++ s ++ read y q d B ∈ gain B (speed*(d-c)+H)) : False := by
  have hab : a ≤ b := (le_max_left _ _).trans (hp.ge.trans
    (hpq.trans (hq.le.trans (min_le_left _ _))))
  have hcd : c ≤ d := (le_max_right _ _).trans (hp.ge.trans
    (hpq.trans (hq.le.trans (min_le_right _ _))))
  obtain ⟨x,z,hx,hz,he,hf,hg⟩ := Rings.split_overlap hy hp hq hpq hs
  exact h.impossible hB hB hx hz he (gain_high hx ha hab hb (gain_closed hf h₁))
    (gain_high hz hc hcd hd (gain_closed hg h₂))

end Band

end Coordinates

end Response

end
end KPZ
