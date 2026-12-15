module

public import KPZ.Matching.Anchor

@[expose] public section

namespace KPZ.Matching

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Response Response.Coordinates Response.Coordinates.Band
open Response.Coordinates.Geometry

open ShortRows

variable {N : ℝ≥0} {T : Scale} {A B : World N} {P : Seed T A} {Q : Seed T B}
    {s : Row → ℝ} {y z : Input} {a b R g : ℝ} {i j x : ℤ} {m : Bool}

def Touch (T : Scale) (A : World N) (y : Input) (a b : ℝ) (i j : ℤ) (g : ℝ) :=
  ∃ u v x w p f q, Anchor T T.K u x ∧ Anchor T T.K v w ∧ a ≤ u ∧ u ≤ v ∧ v ≤ b ∧
    Leg A.y a u i x p ∧ Leg y a u i x p ∧ Leg y u v x w f ∧ Leg A.y v b w j q ∧
    g = p+f+q

namespace Change

variable (E : Change P Q s y z)

private theorem compact (hx : NearZero T.r T.D x) (hi : |(i:ℝ)-x| ≤ 1) :
    NearZero T.r T.K i := by
  unfold NearZero Scale.K at *
  linarith only [abs_sub_abs_le_abs_sub (i:ℝ) x,hx,hi,T.wide]

include E

private theorem contact {w : List Move} (hw : Segment (read y a b) i w)
    (ht : w.length ≤ 1) : Segment (read A.y a b) i w ∨
      NearZero T.r T.K i ∧ NearZero T.r T.K (endpoint i w) := by
  by_cases h : ∃ x, visits i w x ∧ NearZero T.r T.D x
  · obtain ⟨x,hx,h₁⟩ := h
    exact .inr ⟨compact h₁ (dist_visit ht (visits.start _ _) hx),
      compact h₁ (dist_visit ht (visits.finish _ _) hx)⟩
  · exact .inl (E.away hw (fun x hx he => h ⟨x,hx,he⟩))

theorem touch (ha : a ∈ T.S) (hb : b ∈ T.S)
    (hl : -2*(T.r:ℝ) ≤ a) (hr : b ≤ 2*(T.r:ℝ)) (hab : a ≤ b)
    (hg : Leg y a b i j g) : Leg A.y a b i j g ∨ Touch T A y a b i j g := by
  obtain ⟨w,hw,rfl,rfl⟩ := hg
  induction w generalizing a i with
  | nil =>
    rcases E.contact hw (by simp) with hh|⟨h₁,h₂⟩
    · exact .inl ⟨[],hh,rfl,rfl⟩
    · exact .inr ⟨a,b,i,_,0,_,0,⟨T.B_K,le_rfl,ha,hl,hab.trans hr,h₁⟩,
        ⟨T.B_K,le_rfl,hb,hl.trans hab,hr,h₂⟩,le_rfl,hab,le_rfl,Leg.zero P.sound ha _,
        Leg.zero E.oldSound ha _,⟨_,hw,rfl,rfl⟩,Leg.zero P.sound hb _,by simp⟩
  | cons d w ih =>
    change Segment (read y a b) i ([d]++w) at hw
    obtain ⟨c,hc,hu,hv,hf,hg⟩ := E.oldSound.cut ha hb hab hw
    change Leg _ _ _ _ (endpoint i ([d]++w)) (earned _ _ ([d]++w)) ∨
      Touch _ _ _ _ _ _ (endpoint i ([d]++w)) (earned _ _ ([d]++w))
    rw [endpoint_append,earned_append _ c]
    have hd := E.contact hf le_rfl
    rcases ih hc (hl.trans hu) hv hg with ht|⟨u,v,j,x,p,f,q,h₁,h₂,h₃,h₄,h₅,h₆,h₆',h₇,h₈,he⟩
    · rcases hd with hh|⟨h₁,h₂⟩
      · exact .inl (Leg.concat ⟨_,hh,rfl,rfl⟩ ht P.sound ha hc hb hu hv)
      · exact .inr ⟨a,c,i,_,0,_,_,⟨T.B_K,le_rfl,ha,hl,hab.trans hr,h₁⟩,
          ⟨T.B_K,le_rfl,hc,hl.trans hu,hv.trans hr,h₂⟩,le_rfl,hu,hv,
          Leg.zero P.sound ha _,Leg.zero E.oldSound ha _,⟨_,hf,rfl,rfl⟩,ht,by rw [zero_add]⟩
    · right
      rcases hd with hh|⟨h₉,_⟩
      · exact ⟨u,v,j,x,_,_,_,h₁,h₂,hu.trans h₃,h₄,h₅,
          Leg.concat ⟨_,hh,rfl,rfl⟩ h₆ P.sound ha hc h₁.cut hu h₃,
          Leg.concat ⟨_,hf,rfl,rfl⟩ h₆' E.oldSound ha hc h₁.cut hu h₃,h₇,h₈,
          by rw [he]; ring⟩
      · exact ⟨a,v,i,x,0,_,_,⟨T.B_K,le_rfl,ha,hl,hab.trans hr,h₉⟩,h₂,
          le_rfl,hu.trans (h₃.trans h₄),h₅,Leg.zero P.sound ha _,
          Leg.zero E.oldSound ha _,(Leg.concat ⟨_,hf,rfl,rfl⟩ h₆' E.oldSound ha hc h₁.cut hu h₃).concat h₇
            E.oldSound ha h₁.cut h₂.cut (hu.trans h₃) h₄,h₈,by rw [he]; ring⟩

end Change

end
end KPZ.Matching
