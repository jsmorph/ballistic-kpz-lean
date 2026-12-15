module

public import KPZ.Matching.Scoring

@[expose] public section

namespace KPZ.Matching

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Response Response.Coordinates Response.Coordinates.Band
open Response.Coordinates.Geometry

open Response.Coordinates.Coarse Exposure

variable {S : Set ℝ} {y : Input} {a b c d u v : ℝ} {r : ℝ≥0}
    {x i j : ℤ} {w p f h q t : List Move} {D : ℝ}

theorem matching_prefix (hp : Segment (read y a b) i p) (hf : Segment (read y a b) i f)
    (he : p++w = f++t) : p=f ∧ w=t := by
  obtain ⟨_,h₁,h₂⟩ := (hp.and hf).exists
  exact Exposure.matching_prefix h₁ h₂ he

theorem part_unique (h : Part y u a b v x w i p) (h' : Part y u a b v x w j q) :
    i = j ∧ p = q := by
  obtain ⟨l,s,rfl,hl,rfl,hp,_⟩ := h
  obtain ⟨k,t,hk,hk',rfl,hq,_⟩ := h'
  simp only [List.append_assoc] at hk
  obtain ⟨rfl,he⟩ := matching_prefix hl hk' hk
  exact ⟨rfl,(matching_prefix hp hq he).1⟩

theorem part_split (hy : Coarse.Sound S y) (hu : u ∈ S) (hv : v ∈ S)
    (ha : a ∈ S) (hb : b ∈ S) (h₁ : u ≤ a) (h₂ : a ≤ b) (h₃ : b ≤ v)
    (hw : Segment (read y u v) x w) : ∃ i p, Part y u a b v x w i p := by
  obtain ⟨p,q,rfl,hp,hq⟩ := hy.split hu hv ha h₁ (h₂.trans h₃) hw
  obtain ⟨l,s,rfl,hl,hs⟩ := hy.split ha hv hb h₂ h₃ hq
  exact ⟨_,_,p,s,(List.append_assoc ..).symm,hp,rfl,hl,hs⟩

theorem part_sub (hy : Coarse.Sound S y) (hu : u ∈ S) (hv : v ∈ S)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (h₀ : u ≤ a) (h₁ : a ≤ c) (h₂ : c ≤ d) (h₃ : d ≤ b) (h₄ : b ≤ v)
    (hw : Part y u a b v x w i p) (hf : Part y u c d v x w j f) :
    Part y a c d b i p j f := by
  obtain ⟨s,t,rfl,hs,rfl,hp,ht⟩ := hw
  obtain ⟨k,g,hg⟩ := part_split hy ha hb hc hd h₁ h₂ h₃ hp
  have hh : Part y u c d v x (s++p++t) k g := by
    obtain ⟨l,r,rfl,hl,rfl,hg,hr⟩ := hg
    refine ⟨s++l,r++t,by simp,hy.concat hu ha hc h₀ h₁ hs hl,endpoint_append ..,hg,
      hy.concat hd hb hv h₃ h₄ hr ?_⟩
    simpa only [endpoint_append] using ht
  obtain ⟨rfl,rfl⟩ := part_unique hh hf
  exact hg

theorem boxed_part (h : Part y u a b v x w i f) (hb : Boxed r D x w) : Boxed r D i f := by
  obtain ⟨p,q,rfl,_,rfl,_⟩ := h
  rintro z ⟨s,t,hf,rfl⟩
  exact hb ⟨p++s,t++q,by simp [hf],endpoint_append ..⟩

private theorem before_of_not_meet {r : History} (hp : Path r i p)
    (hq : Path r j q) (he : ¬ Meets i p j q r) (hlt : endpoint i p < endpoint j q) : i < j := by
  induction r generalizing i j p q with
  | nil => cases hp; cases hq; exact hlt
  | cons k r ih =>
    have hij : i ≠ j := by rintro rfl; exact he (.start hp hq)
    cases hp with
    | skip hi hp =>
      have h₁ : Path [k] i [] := .skip hi (.nil _)
      cases hq with
      | skip hj hq =>
        have h₂ : Path [k] j [] := .skip hj (.nil _)
        exact ih hp hq (fun h => he (.prepend h₁ h₂ h)) hlt
      | act b hq =>
        have h₂ : Path [k] k [b] := .act b (.nil _)
        have hl := ih hp hq (fun h => he (.prepend h₁ h₂ h)) hlt
        cases b <;> simp [Move.dest] at hl <;> omega
    | act b hp =>
      have h₁ : Path [k] k [b] := .act b (.nil _)
      cases hq with
      | skip hj hq =>
        have h₂ : Path [k] j [] := .skip hj (.nil _)
        have hl := ih hp hq (fun h => he (.prepend h₁ h₂ h)) hlt
        cases b <;> simp [Move.dest] at hl <;> omega
      | act => exact (hij rfl).elim

theorem ordered {ω : Slice} (hp : Segment ω i p) (hq : Segment ω j q)
    (he : Apart ω i p j q) (hlt : endpoint i p < endpoint j q) : i < j := by
  obtain ⟨_,h₁,h₂,h₃⟩ := (hp.and (hq.and he)).exists
  exact before_of_not_meet h₁ h₂ h₃ hlt

theorem apart_symm {ω : Slice} (he : Apart ω i p j q) : Apart ω j q i p := by
  filter_upwards [he] with B h hn
  obtain ⟨a,b,c,d,e,f,z,hr,h₁,h₂,hc,he',hz,hz',hd,hf⟩ := hn
  exact h ⟨a,b,e,f,c,d,z,hr,h₂,h₁,he',hc,hz',hz,hf,hd⟩

end
end KPZ.Matching
