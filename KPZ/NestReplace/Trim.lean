module

public import KPZ.NestReplace.Time
public import KPZ.NestReplace.Boundary

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Nest

open Coarse Band

variable {S : Set ℝ} {y z : Input} {i j x : ℤ} {u v a b K L N : ℝ}
  {p q w f : List Move} {J : Problem N} {F : Frame} {e : Ends} {D : Box}

variable {g : List Move}

private theorem cut_before (hy : Sound S y) (hz : Sound S z)
    (he : Set.EqOn y z (rectangle u v D)ᶜ) (hu : u ∈ S) (hv : v ∈ S)
    (huv : u ≤ v) (hp : Segment (read y u v) x (p++q)) (ha : p = [] ∨ Avoids D x p) :
    ∃ a ∈ S, u ≤ a ∧ a ≤ v ∧ Segment (read y u a) x p ∧
      Segment (read z u a) x p ∧ Segment (read y a v) (endpoint x p) q := by
  rcases ha with rfl | hd
  · exact ⟨u,hu,le_rfl,huv,hy.empty _ hu,hz.empty _ hu,hp⟩
  obtain ⟨a,ha,hl,hr,hp,hq⟩ := hy.cut hu hv huv hp
  exact ⟨a,ha,hl,hr,hp,away_segment hy hz he hp hd,hq⟩

private theorem cut_after (hy : Sound S y) (hz : Sound S z)
    (he : Set.EqOn y z (rectangle u v D)ᶜ) (ha : a ∈ S) (hv : v ∈ S)
    (hav : a ≤ v) (hp : Segment (read y a v) x (f++g))
    (hg : g = [] ∨ Avoids D (endpoint x f) g) :
    ∃ b ∈ S, a ≤ b ∧ b ≤ v ∧ Segment (read y a b) x f ∧
      Segment (read y b v) (endpoint x f) g ∧ Segment (read z b v) (endpoint x f) g := by
  rcases hg with rfl | hd
  · rw [List.append_nil] at hp
    exact ⟨v,hv,hav,le_rfl,hp,hy.empty _ hv,hz.empty _ hv⟩
  obtain ⟨b,hb,hl,hr,hf,hg⟩ := hy.cut ha hv hav hp
  exact ⟨b,hb,hl,hr,hf,hg,away_segment hy hz he hg hd⟩

theorem trim (hy : Sound S y) (hz : Sound S z)
    (he : Set.EqOn y z (rectangle u v D)ᶜ) (hu : u ∈ S) (hv : v ∈ S)
    (huv : u ≤ v) (hp : Segment (read y u v) x w) :
    Segment (read z u v) x w ∨
    ∃ a ∈ S, ∃ b ∈ S, u ≤ a ∧ a ≤ b ∧ b ≤ v ∧ ∃ r f g,
      w = r++f++g ∧ Segment (read y u a) x r ∧ Segment (read z u a) x r ∧
      adj D (endpoint x r) ∧ Segment (read y a b) (endpoint x r) f ∧
      adj D (endpoint (endpoint x r) f) ∧
      Segment (read y b v) (endpoint (endpoint x r) f) g ∧
      Segment (read z b v) (endpoint (endpoint x r) f) g := by
  by_cases hh : Hits D x w
  swap
  · exact .inl (away_segment hy hz he hp (avoids_iff.mpr hh))
  obtain ⟨r,q,rfl,hr,he',hd⟩ := before_hit hh
  obtain ⟨f,g,rfl,hf,hg⟩ := after_hit he'
  obtain ⟨a,ha,h₁,h₂,h₃,h₄,h₅⟩ := cut_before hy hz he hu hv huv hp hd
  obtain ⟨b,hb,h₆,h₇,h₈,h₉,h₁₀⟩ := cut_after hy hz he ha hv h₂ h₅ hg
  exact .inr ⟨a,ha,b,hb,h₁,h₆,h₇,r,f,g,(List.append_assoc ..).symm,
    h₃,h₄,hr,h₈,hf,h₉,h₁₀⟩


end Nest

end Coordinates

end Response

end
end KPZ
