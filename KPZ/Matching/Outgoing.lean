module

public import KPZ.Matching.Incoming

@[expose] public section

namespace KPZ.Matching

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Response Response.Coordinates Response.Coordinates.Band
open Response.Coordinates.Geometry

open ShortRows

variable {N : ℝ≥0} {T : Scale} {A B : World N} {P : Seed T A} {Q : Seed T B}
    {s : Row → ℝ} {y z : Input} {g : ℝ} {x : ℤ}

def Outgoing.link (I : Outgoing P Q s y x g) (z : Input) : Prop :=
  ∃ i u v w, A.Back z ((T.r:ℝ)/2) i u ∧ Leg y ((T.r:ℝ)/2) I.inner.u i I.inner.x v ∧
    Leg y T.gate ((T.r:ℝ)/2) x i w ∧ g = w+u ∧ I.head = w+v

namespace Change

variable (E : Change P Q s y z)
include E

set_option maxHeartbeats 800000 in
theorem classify_right (h : A.Back z T.gate x g) :
    Backward T A y x g (rightGain s-T.H/2) ∨ ∃ I : Outgoing P Q s y x g, I.link z := by
  have ht : 2*(T.r:ℝ) ≤ A.last := by linarith only [P.room.right,T.real_pos]
  have h₁ : (T.r:ℝ) ≤ 2*T.r := by linarith only [T.real_pos]
  have h₂ : (T.r:ℝ)/2 ≤ T.r := by linarith only [T.real_pos]
  have h₃ : -2*(T.r:ℝ) ≤ (T.r:ℝ)/2 := by linarith only [T.real_pos]
  obtain ⟨i,gi',gi,hi',hi,e₁⟩ := h.split E.new T.height T.pHalf T.before
    (h₂.trans (h₁.trans ht))
  obtain ⟨j,gj',gj,hj',hj,e₂⟩ := hi.split E.new T.pHalf T.p1 h₂ (h₁.trans ht)
  obtain ⟨l,gl',gl,hl',hl,e₃⟩ := hj.split E.new T.p1 T.p2 h₁ ht
  have he := hl.read_eq E.late
  have hd := hi'.read_eq (E.center (by linarith only [T.real_pos,T.gate_pos']) le_rfl)
  have ho := mul_le_mul_of_nonneg_right (E.large .posOuter) T.Z_pos.le
  have hn := mul_le_mul_of_nonneg_right (E.large .posInner) T.Z_pos.le
  have hB := mul_le_mul_of_nonneg_right T.BL T.Z_pos.le
  have hF := mul_le_mul_of_nonneg_right T.FL T.Z_pos.le
  have hL := mul_pos T.L_pos T.Z_pos
  rw [Scale.large] at ho hn
  rcases Contact.split E.fourth (h₃.trans h₂) le_rfl hl' with old|⟨u,p,q,hp,hq,he₁⟩
  · left
    have h0 := he.extend old E.old T.p1 T.p2 h₁ ht
    rcases Contact.split E.third h₃ h₁ hj' with old'|⟨v,f,r,hf,hr,he₂⟩
    · have h' := (h0.extend old' E.old T.pHalf T.p1 h₂ (h₁.trans ht)).extend hd
        E.old T.height T.pHalf T.before (h₂.trans (h₁.trans ht))
      refine ⟨_,h',?_⟩
      rw [rightGain,Scale.large]
      linarith only [ho,hn,hL,e₁,e₂,e₃]
    · have h' := h0.extend hr E.old v.right.cut T.p1 v.stop (h₁.trans ht)
      have hc := E.old_right v.right h'
      have hs := hd.concat hf E.oldSound T.height T.pHalf v.left.cut T.before v.start
      apply E.backward v.left (T.before.trans v.start) hs
      rw [rightGain,Scale.large]
      linarith only [ho,hB,hF,hL,e₁,e₂,e₃,he₂,hc,v.limit]
  · have h0 := he.extend hq E.old u.right.cut T.p2 u.stop ht
    have h' := h0.read_eq (E.outside (.inr (u.start.trans u.order)))
    have hc : q+gl ≤ 2*T.F*T.Z := P.back_cap u.right h'
    rcases Contact.split E.third h₃ h₁ hj' with old'|⟨v,f,r,hf,hr,he₂⟩
    · left
      have hs := (hd.concat old' E.oldSound T.height T.pHalf T.p1 T.before h₂).concat hp
        E.oldSound T.height T.p1 u.left.cut (T.before.trans h₂) u.start
      apply E.backward u.left ((T.before.trans h₂).trans u.start) hs
      rw [rightGain,Scale.large]
      linarith only [hn,hB,hF,hL,e₁,e₂,e₃,he₁,hc,u.limit]
    · have hm := hr.concat hp E.oldSound v.right.cut T.p1 u.left.cut v.stop u.start
      have hs := hd.concat hf E.oldSound T.height T.pHalf v.left.cut T.before v.start
      by_cases hu : u.high ∧ v.high
      · exact .inr ⟨⟨u,v,hu.1,hu.2,_,_,_,h',hm,hs,by linarith only [e₁,e₂,e₃,he₁,he₂]⟩,
          i,_,_,_,hi,hf,hd,e₁,rfl⟩
      left
      have hb : r+p ≤ T.F*T.Z :=
        cap E.localRows hm v.right u.left.cut (v.stop.trans u.start) u.left.high
      apply E.backward v.left (T.before.trans v.start) hs
      rw [rightGain,Scale.large]
      rcases not_and_or.mp hu with h|h
      · have hl₀ := u.low h
        rw [Scale.large] at hl₀
        linarith only [hB,hF,hL,e₁,e₂,e₃,he₁,he₂,hc,hl₀,v.limit,hb]
      · have hl₀ := v.low h
        rw [Scale.large] at hl₀
        linarith only [hB,hF,hL,e₁,e₂,e₃,he₁,he₂,hc,hl₀,u.limit,hb]

theorem price_right (h : A.Back z T.gate x g) :
    Backward T A y x g (rightGain s+20*T.L) := by
  rcases E.classify_right h with ⟨k,hk,he⟩|hh
  · exact ⟨k,hk,he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (by linarith only [T.H_ge,T.L_pos]) T.Z_pos.le))⟩
  obtain ⟨I,_⟩ := hh
  have hc : I.stop ≤ 2*T.F*T.Z := P.back_cap I.outer.right I.back
  have hb : I.gap ≤ T.F*T.Z := cap E.localRows I.short I.inner.right I.outer.left.cut
    (I.inner.stop.trans I.outer.start) I.outer.left.high
  apply E.backward I.inner.left (T.before.trans I.inner.start) I.middle
  rw [rightGain]
  linarith only [hc,hb,I.total,I.outer.limit,I.inner.limit,
    mul_le_mul_of_nonneg_right T.BL T.Z_pos.le,mul_le_mul_of_nonneg_right T.FL T.Z_pos.le,
    mul_pos T.L_pos T.Z_pos]

end Change

end
end KPZ.Matching
