module

public import KPZ.Matching.Paths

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

theorem path_to (hx : NearZero T.r T.w₀ x) (h : A.Front m z (-T.gate) x g)
    (hs : (leftGain s-6*T.z)*T.Z ≤ g) : PathTo T A B m z x g := by
  have hs' : (leftGain s-1)*T.Z ≤ g :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith only [T.z_le]) T.Z_pos.le) hs
  obtain ⟨I,hI⟩ := E.left_rows hx h hs'
  obtain ⟨hi,hi'⟩ := I.lower E hs'
  obtain ⟨i,u,v,w,hu,hv,⟨p,hp,he,hw,hb⟩,hu',hv'⟩ := I.retain E hI hi'
  have hr := E.toInner (by linarith only [T.real_pos])
    (by linarith only [T.real_pos,T.gate_pos']) (.inl le_rfl) hp (hb.mono T.pos T.GD)
  obtain ⟨n,k,hk,hk'⟩ := I.rejoin E hi T.mFourth le_rfl T.band_left.order T.mFourth
    le_rfl (by linarith only [T.real_pos]) (by rw [sub_self,abs_zero]; exact T.gate_pos'.le)
    hb.start (by rw [sub_self,abs_zero]; have := T.s_pos; have := T.W_pos; positivity) hv
  have hf := hk.front Q.sampled Q.room T.m8 T.mFourth (by linarith only [T.real_pos])
  obtain ⟨l,hl,hl'⟩ := Q.complete_left (E.fine.prescribed hx)
  rw [← he] at hx hl
  refine ⟨i,u,p,hu,Q.qualifies_left hf hr hl ?_ hx,he,hu'.trans (by rw [hw])⟩
  linarith only [hs,hk',hl',hu',hv',hw,mul_le_mul_of_nonneg_right T.t_z T.Z_pos.le,
    mul_pos T.z_pos T.Z_pos]

theorem path_from (hx : NearZero T.r T.w₀ x) (h : A.Back z T.gate x g)
    (hs : (rightGain s-3*T.z)*T.Z ≤ g) : PathFrom T A B z x g := by
  have hs' : (rightGain s-1)*T.Z ≤ g :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith only [T.z_le]) T.Z_pos.le) hs
  obtain ⟨O,hO⟩ := E.right_rows hx h hs'
  obtain ⟨hi,hi'⟩ := O.lower E hs'
  obtain ⟨i,u,v,w,hu,hv,⟨p,hp,he,hw,hb⟩,hu',hv'⟩ := O.retain E hO hi'
  have hr := E.toInner (by linarith only [T.real_pos,T.gate_pos'])
    (by linarith only [T.real_pos]) (.inr le_rfl) hp (hb.mono T.pos T.GD)
  have hb' := hb.finish
  rw [he] at hb'
  obtain ⟨k,hk,hk'⟩ := O.rejoin E hi T.pFourth T.band_right.order le_rfl T.pFourth
    (by linarith only [T.real_pos]) le_rfl (by rw [sub_self,abs_zero]; exact T.gate_pos'.le)
    hb' (by rw [sub_self,abs_zero]; have := T.s_pos; have := T.W_pos; positivity) hv
  have hf := hk.back Q.sampled Q.room T.p8 T.pFourth (by linarith only [T.real_pos])
  obtain ⟨l,hl,hl'⟩ := Q.complete_right (E.fine.prescribed hx)
  rw [← he] at hu hf
  refine ⟨u,p,hu,Q.qualifies_right hl hr hf ?_ hx,hu'.trans (by rw [hw])⟩
  linarith only [hs,hk',hl',hu',hv',hw,mul_le_mul_of_nonneg_right T.t_z T.Z_pos.le,
    mul_pos T.z_pos T.Z_pos]

end Change

end
end KPZ.Matching
