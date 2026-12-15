module

public import KPZ.Matching.Touch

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

theorem cap (hy : RegularOn T y) (h : Leg y a b i j g)
    (ha : Anchor T R a i) (hb : b ∈ T.S) (hab : a ≤ b) (hhi : b ≤ 2*(T.r:ℝ)) :
    g ≤ T.μ.C R*T.Z := by
  obtain ⟨w,hw,rfl,rfl⟩ := h
  exact hy.cap ha.one ha.large
    ⟨ha.cut,hb,by linarith only [ha.low,T.real_pos],hab,by linarith only [hhi,T.real_pos]⟩
    hw (.inl ha.site)

theorem cap' (hy : RegularOn T y) (h : Leg y a b i j g)
    (hb : Anchor T R b j) (ha : a ∈ T.S) (hab : a ≤ b) (hlo : -2*(T.r:ℝ) ≤ a) :
    g ≤ T.μ.C R*T.Z := by
  obtain ⟨w,hw,rfl,rfl⟩ := h
  exact hy.cap hb.one hb.large
    ⟨ha,hb.cut,by linarith only [hlo,T.real_pos],hab,by linarith only [hb.high,T.real_pos]⟩
    hw (.inr hb.site)

namespace Change

variable (E : Change P Q s y z)
include E

theorem old_front (ha : a ∈ T.S) (hl : -2*(T.r:ℝ) ≤ a) (hr : a ≤ 2*(T.r:ℝ))
    (h : A.Front m y a x g) : ∃ k, A.Front m A.y a x k ∧ g ≤ k+5*T.L*T.Z := by
  have ht : A.first ≤ -2*T.r := by linarith only [T.real_pos,P.room.left]
  obtain ⟨i,p,f,hp,hf,rfl⟩ := h.split E.old T.m2 ha ht hl
  have hu := hp.read_eq (E.outside (.inl (by linarith only [T.real_pos])))
  rcases E.touch T.m2 ha le_rfl hr hl hf with hh|⟨u,v,j,k,r,w,t,h₁,h₂,h₃,h₄,h₅,h₆,_,hw,h₇,he⟩
  · exact ⟨_,hu.extend hh P.sampled T.m2 ha ht hl,
      le_add_of_nonneg_right (mul_nonneg (by linarith only [T.L_pos]) T.Z_pos.le)⟩
  have hc : p+r ≤ 2*T.L*T.Z := P.front_cap h₁ (hu.extend h₆ P.sampled T.m2 h₁.cut ht h₃)
  have hs : w ≤ T.L*T.Z := cap E.localRows hw h₁ h₂.cut h₄ h₂.high
  obtain ⟨l,hl',hl''⟩ := P.standing.front m h₂
  refine ⟨_,hl'.extend h₇ P.sampled h₂.cut ha (ht.trans h₂.low) h₅,?_⟩
  change -2*T.L*T.Z ≤ l at hl''
  linarith only [hc,hs,hl'',he]

theorem old_back (ha : a ∈ T.S) (hl : -2*(T.r:ℝ) ≤ a) (hr : a ≤ 2*(T.r:ℝ))
    (h : A.Back y a x g) : ∃ k, A.Back A.y a x k ∧ g ≤ k+5*T.L*T.Z := by
  have ht : 2*(T.r:ℝ) ≤ A.last := by linarith only [T.real_pos,P.room.right]
  obtain ⟨i,f,p,hf,hp,rfl⟩ := h.split E.old ha T.p2 hr ht
  have hu := hp.read_eq (E.outside (.inr (by linarith only [T.real_pos])))
  rcases E.touch ha T.p2 hl le_rfl hr hf with hh|⟨u,v,j,k,r,w,t,h₁,h₂,h₃,h₄,h₅,h₆,_,hw,h₇,he⟩
  · exact ⟨_,hu.extend hh P.sampled ha T.p2 hr ht,
      le_add_of_nonneg_right (mul_nonneg (by linarith only [T.L_pos]) T.Z_pos.le)⟩
  have hc : t+p ≤ 2*T.L*T.Z := P.back_cap h₂ (hu.extend h₇ P.sampled h₂.cut T.p2 h₅ ht)
  have hs : w ≤ T.L*T.Z := cap E.localRows hw h₁ h₂.cut h₄ h₂.high
  obtain ⟨l,hl',hl''⟩ := P.standing.back h₁
  refine ⟨_,hl'.extend h₆ P.sampled ha h₁.cut h₃ (h₁.high.trans ht),?_⟩
  change -2*T.L*T.Z ≤ l at hl''
  linarith only [hc,hs,hl'',he]

theorem old_left (ha : Anchor T R a x) (h : A.Front m y a x g) : g ≤ 7*T.L*T.Z := by
  obtain ⟨_,h₁,h₂⟩ := E.old_front ha.cut ha.low ha.high h
  have hh : _ ≤ 2*T.L*T.Z := P.front_cap ha.wide h₁
  linarith only [h₂,hh]

theorem old_right (ha : Anchor T R a x) (h : A.Back y a x g) : g ≤ 7*T.L*T.Z := by
  obtain ⟨_,h₁,h₂⟩ := E.old_back ha.cut ha.low ha.high h
  have hh : _ ≤ 2*T.L*T.Z := P.back_cap ha.wide h₁
  linarith only [h₂,hh]

end Change

end
end KPZ.Matching
