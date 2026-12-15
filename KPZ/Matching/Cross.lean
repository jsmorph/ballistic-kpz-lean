module

public import KPZ.Matching.ChangedPaths

@[expose] public section

namespace KPZ.Matching

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Response Response.Coordinates Response.Coordinates.Band
open Response.Coordinates.Geometry

open ShortRows

variable {N : ℝ≥0} {T : Scale} {A B : World N} {P : Seed T A} {Q : Seed T B}
    {s : Row → ℝ} {y z : Input} {a b g l u v : ℝ} {x i j : ℤ} {m n : Bool}

namespace Change

variable (E : Change P Q s y z)
include E

theorem cross_left (h : PathTo T A B m z x g) (h' : PathTo T B B m B.y i l) :
    ∃ u v, A.Front m z (-T.gate) i u ∧ B.Front m B.y (-T.gate) x v ∧ g+l = u+v := by
  obtain ⟨j,k,p,hk,hp,rfl,rfl⟩ := h
  obtain ⟨j',k',q,hk',hq,rfl,rfl⟩ := h'
  have hm := hp.meet hq Q T.band_left (by linarith only [T.gate_le,T.real_pos])
  obtain ⟨f,d,hf,hd,he,he',hu,hb,_⟩ := swap_boxed (a := -(T.r:ℝ)/4) (b := -T.gate)
    (Q.sound.reg.consistent _ _) hm (hp.boxed Q T.band_left) (hq.boxed Q T.band_left)
  have hy := E.fromInner (by linarith only [T.real_pos])
    (by linarith only [T.real_pos,T.gate_pos']) (.inl le_rfl) hf hb
  have hz : Segment (read z (-(T.r:ℝ)/4) (-T.gate)) j f := by
    rw [E.center (by linarith only [T.real_pos]) (by linarith only [T.real_pos,T.gate_pos'])]
    exact hy
  refine ⟨_,_,hk.extend ⟨f,hz,he,rfl⟩ E.new T.mFourth T.neg_height
    (by linarith only [T.real_pos,P.room.left]) T.band_left.order,
    hk'.extend ⟨d,hd,he',rfl⟩ Q.sampled T.mFourth T.neg_height
    (by linarith only [T.real_pos,Q.room.left]) T.band_left.order,?_⟩
  linarith only [hu]

theorem cross_right (h : PathFrom T A B z x g) (h' : PathFrom T B B B.y i l) :
    ∃ u v, A.Back z T.gate i u ∧ B.Back B.y T.gate x v ∧ g+l = u+v := by
  obtain ⟨k,p,hk,hp,rfl⟩ := h
  obtain ⟨k',q,hk',hq,rfl⟩ := h'
  have hm := hp.meet hq Q T.band_right (by linarith only [T.gate_le,T.real_pos])
  obtain ⟨f,d,hf,hd,he,he',hu,_,hb⟩ := swap_boxed (a := T.gate) (b := (T.r:ℝ)/4)
    (Q.sound.reg.consistent _ _) hm (hp.boxed Q T.band_right) (hq.boxed Q T.band_right)
  have hy := E.fromInner (by linarith only [T.real_pos,T.gate_pos'])
    (by linarith only [T.real_pos]) (.inr le_rfl) hd hb
  have hz : Segment (read z T.gate ((T.r:ℝ)/4)) i d := by
    rw [E.center (by linarith only [T.real_pos,T.gate_pos']) (by linarith only [T.real_pos])]
    exact hy
  refine ⟨_,_,hk.extend ⟨d,hz,he',rfl⟩ E.new T.height T.pFourth T.band_right.order
    (by linarith only [T.real_pos,P.room.right]),hk'.extend ⟨f,hf,he,rfl⟩ Q.sampled
    T.height T.pFourth T.band_right.order (by linarith only [T.real_pos,Q.room.right]),?_⟩
  linarith only [hu]

end Change

end
end KPZ.Matching
