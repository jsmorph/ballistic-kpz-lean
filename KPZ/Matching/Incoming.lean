module

public import KPZ.Matching.Contact

@[expose] public section

namespace KPZ.Matching

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Response Response.Coordinates Response.Coordinates.Band
open Response.Coordinates.Geometry

open ShortRows

variable {N : ℝ≥0} {T : Scale} {A B : World N} {P : Seed T A} {Q : Seed T B}
    {s : Row → ℝ} {y z : Input} {g : ℝ} {x : ℤ} {m : Bool}

def Incoming.link (I : Incoming P Q s y m x g) (z : Input) : Prop :=
  ∃ i u v w, A.Front m z (-(T.r:ℝ)/2) i u ∧ Leg y I.inner.v (-(T.r:ℝ)/2) I.inner.z i v ∧
    Leg y (-(T.r:ℝ)/2) (-T.gate) i x w ∧ g = u+w ∧ I.tail = v+w

namespace Change

variable (E : Change P Q s y z)
include E

set_option maxHeartbeats 800000 in
theorem classify_left (h : A.Front m z (-T.gate) x g) :
    Forward T A y m x g (leftGain s-T.H/2) ∨ ∃ I : Incoming P Q s y m x g, I.link z := by
  have ht : A.first ≤ -2*T.r := by linarith only [P.room.left,T.real_pos]
  have h₁ : -2*(T.r:ℝ) ≤ -T.r := by linarith only [T.real_pos]
  have h₂ : -(T.r:ℝ) ≤ -(T.r:ℝ)/2 := by linarith only [T.real_pos]
  have h₃ : -(T.r:ℝ)/2 ≤ 2*T.r := by linarith only [T.real_pos]
  obtain ⟨i,gi,gi',hi,hi',e₁⟩ := h.split E.new T.mHalf T.neg_height
    ((ht.trans h₁).trans h₂) T.after
  obtain ⟨j,gj,gj',hj,hj',e₂⟩ := hi.split E.new T.m1 T.mHalf (ht.trans h₁) h₂
  obtain ⟨l,gl,gl',hl,hl',e₃⟩ := hj.split E.new T.m2 T.m1 ht h₁
  have he := hl.read_eq E.early
  have hd := hi'.read_eq (E.center le_rfl (by linarith only [T.real_pos,T.gate_pos']))
  have ho := mul_le_mul_of_nonneg_right (E.large .negOuter) T.Z_pos.le
  have hn := mul_le_mul_of_nonneg_right (E.large .negInner) T.Z_pos.le
  have hB := mul_le_mul_of_nonneg_right T.BL T.Z_pos.le
  have hF := mul_le_mul_of_nonneg_right T.FL T.Z_pos.le
  have hL := mul_pos T.L_pos T.Z_pos
  rw [Scale.large] at ho hn
  rcases Contact.split E.first le_rfl (h₂.trans h₃) hl' with old|⟨u,p,q,hp,hq,he₁⟩
  · left
    have h0 := he.extend old E.old T.m2 T.m1 ht h₁
    rcases Contact.split E.second h₁ h₃ hj' with old'|⟨v,f,r,hf,hr,he₂⟩
    · have h' := (h0.extend old' E.old T.m1 T.mHalf (ht.trans h₁) h₂).extend hd
        E.old T.mHalf T.neg_height ((ht.trans h₁).trans h₂) T.after
      refine ⟨_,h',?_⟩
      rw [leftGain,Scale.large]
      linarith only [ho,hn,hL,e₁,e₂,e₃]
    · have h' := h0.extend hf E.old T.m1 v.left.cut (ht.trans h₁) v.start
      have hc := E.old_left v.left h'
      have hs := hr.concat hd E.oldSound v.right.cut T.mHalf T.neg_height v.stop T.after
      apply E.forward v.right (v.stop.trans T.after) hs
      rw [leftGain,Scale.large]
      linarith only [ho,hB,hF,hL,e₁,e₂,e₃,he₂,hc,v.limit]
  · have h0 := he.extend hp E.old T.m2 u.left.cut ht u.start
    have h' := h0.read_eq (E.outside (.inl (u.order.trans u.stop)))
    have hc : gl+p ≤ 2*T.F*T.Z := P.front_cap u.left h'
    rcases Contact.split E.second h₁ h₃ hj' with old'|⟨v,f,r,hf,hr,he₂⟩
    · left
      have hs := (hq.concat old' E.oldSound u.right.cut T.m1 T.mHalf u.stop h₂).concat hd
        E.oldSound u.right.cut T.mHalf T.neg_height (u.stop.trans h₂) T.after
      apply E.forward u.right ((u.stop.trans h₂).trans T.after) hs
      rw [leftGain,Scale.large]
      linarith only [hn,hB,hF,hL,e₁,e₂,e₃,he₁,hc,u.limit]
    · have hm := hq.concat hf E.oldSound u.right.cut T.m1 v.left.cut u.stop v.start
      have hs := hr.concat hd E.oldSound v.right.cut T.mHalf T.neg_height v.stop T.after
      by_cases hu : u.high ∧ v.high
      · exact .inr ⟨⟨u,v,hu.1,hu.2,_,_,_,h',hm,hs,by linarith only [e₁,e₂,e₃,he₁,he₂]⟩,
          i,_,_,_,hi,hr,hd,e₁,rfl⟩
      left
      have hb : q+f ≤ T.F*T.Z :=
        cap E.localRows hm u.right v.left.cut (u.stop.trans v.start) v.left.high
      apply E.forward v.right (v.stop.trans T.after) hs
      rw [leftGain,Scale.large]
      rcases not_and_or.mp hu with h|h
      · have hl₀ := u.low h
        rw [Scale.large] at hl₀
        linarith only [hB,hF,hL,e₁,e₂,e₃,he₁,he₂,hc,hl₀,v.limit,hb]
      · have hl₀ := v.low h
        rw [Scale.large] at hl₀
        linarith only [hB,hF,hL,e₁,e₂,e₃,he₁,he₂,hc,hl₀,u.limit,hb]

theorem price_left (h : A.Front m z (-T.gate) x g) :
    Forward T A y m x g (leftGain s+20*T.L) := by
  rcases E.classify_left h with ⟨k,hk,he⟩|hh
  · exact ⟨k,hk,he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (by linarith only [T.H_ge,T.L_pos]) T.Z_pos.le))⟩
  obtain ⟨I,_⟩ := hh
  have hc : I.start ≤ 2*T.F*T.Z := P.front_cap I.outer.left I.front
  have hb : I.gap ≤ T.F*T.Z := cap E.localRows I.short I.outer.right I.inner.left.cut
    (I.outer.stop.trans I.inner.start) I.inner.left.high
  apply E.forward I.inner.right (I.inner.stop.trans T.after) I.middle
  rw [leftGain]
  linarith only [hc,hb,I.total,I.outer.limit,I.inner.limit,
    mul_le_mul_of_nonneg_right T.BL T.Z_pos.le,mul_le_mul_of_nonneg_right T.FL T.Z_pos.le,
    mul_pos T.L_pos T.Z_pos]

end Change

end
end KPZ.Matching
