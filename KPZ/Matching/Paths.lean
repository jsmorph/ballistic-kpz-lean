module

public import KPZ.Matching.Retain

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

theorem Qualified.boxed {p : List Move} (h : Qualified T B m a b x p)
    (Q : Seed T B) (hs : Span T.S T.r a b) : Boxed T.r T.D x p := by
  obtain ⟨_,_,_,⟨_,_,hg,hr⟩,hf⟩ := h
  exact boxed_part (part_sub Q.sampled.toSound (horizons_start _ _ _)
    (horizons_stop _ _ _) (horizons_subset _ _ _ T.m8) (horizons_subset _ _ _ T.p8)
    (horizons_subset _ _ _ hs.left) (horizons_subset _ _ _ hs.right) Q.room.left
    (by linarith only [hs.low,T.real_pos]) hs.order (by linarith only [hs.high,T.real_pos])
    Q.room.right hg hf) hr

def PathTo (T : Scale) (A B : World N) (m : Bool) (z : Input) (x : ℤ) (g : ℝ) :=
  ∃ i k p, A.Front m z (-(T.r:ℝ)/4) i k ∧
    Qualified T B m (-(T.r:ℝ)/4) (-T.gate) i p ∧
    endpoint i p = x ∧ g = k+earned (-(T.r:ℝ)/4) (-T.gate) p

def PathFrom (T : Scale) (A B : World N) (z : Input) (x : ℤ) (g : ℝ) :=
  ∃ k p, A.Back z ((T.r:ℝ)/4) (endpoint x p) k ∧
    Qualified T B false T.gate ((T.r:ℝ)/4) x p ∧ g = earned T.gate ((T.r:ℝ)/4) p+k

theorem Scale.shrink (T : Scale) (hx : NearZero T.r T.w₀ x) : NearZero T.r 1 x :=
  hx.mono T.pos (by linarith only [T.gate_small])

namespace Seed

variable (Q : Seed T B)
include Q

theorem complete_left (h : T.Request T.z x) :
    ∃ l, B.Back B.y (-T.gate) x l ∧ -2*T.z*T.Z ≤ l := by
  obtain ⟨k,hk,hk'⟩ := loop Q.localRows h
  obtain ⟨l,hl,hl'⟩ := Q.original_right h
  exact ⟨_,hl.extend hk Q.sampled T.neg_height T.height (by linarith only [T.gate_pos'])
    (by linarith only [T.gate_le,T.real_pos,Q.room.right]),by linarith only [hk',hl']⟩

theorem complete_right (h : T.Request T.z x) :
    ∃ l, B.Front false B.y T.gate x l ∧ -5*T.z*T.Z ≤ l := by
  obtain ⟨k,hk,hk'⟩ := loop Q.localRows h
  obtain ⟨l,hl,hl'⟩ := Q.original_left false h
  exact ⟨_,hl.extend hk Q.sampled T.neg_height T.height
    (by linarith only [T.gate_le,T.real_pos,Q.room.left]) (by linarith only [T.gate_pos']),
    by linarith only [hk',hl']⟩

theorem qualifies_left {p : List Move} (h : B.Front n B.y (-(T.r:ℝ)/4) i g)
    (hp : Segment (read B.y (-(T.r:ℝ)/4) (-T.gate)) i p)
    (hq : B.Back B.y (-T.gate) (endpoint i p) l)
    (hs : penalty T m n*T.Z-20*T.z*T.Z ≤ g+earned (-(T.r:ℝ)/4) (-T.gate) p+l)
    (hx : NearZero T.r T.w₀ (endpoint i p)) :
    Qualified T B m (-(T.r:ℝ)/4) (-T.gate) i p := by
  have hu := (h.extend (Leg.mk hp) Q.sampled T.mFourth T.neg_height
    (by linarith only [Q.room.left,T.real_pos]) T.band_left.order).bound hq Q.sampled
    T.neg_height (by linarith only [Q.room.left,T.gate_le,T.real_pos])
    (by linarith only [Q.room.right,T.gate_pos',T.real_pos]) (Q.maximum n)
  have hv : 20*T.z*T.Z < T.ξ*T.Z := by
    apply mul_lt_mul_of_pos_right _ T.Z_pos
    unfold Scale.z
    linarith only [T.ξ_pos,T.ξ_le]
  have he : m=n := penalty_eq ((mul_lt_mul_iff_left₀ T.Z_pos).mp (by linarith only [hs,hv,hu]))
  subst n
  refine visit_qualified Q h hp hq T.band_left ?_ (.inr ⟨?_,T.shrink hx⟩)
  · linarith only [hs,hv,mul_nonneg (penalty_nonneg T m m) T.Z_pos.le]
  · rw [abs_neg,abs_of_pos T.gate_pos']
    linarith only [T.gate_le,T.real_pos]

theorem qualifies_right {p : List Move} (h : B.Front false B.y T.gate x g)
    (hp : Segment (read B.y T.gate ((T.r:ℝ)/4)) x p)
    (hq : B.Back B.y ((T.r:ℝ)/4) (endpoint x p) l)
    (hs : -20*T.z*T.Z ≤ g+earned T.gate ((T.r:ℝ)/4) p+l) (hx : NearZero T.r T.w₀ x) :
    Qualified T B false T.gate ((T.r:ℝ)/4) x p := by
  refine visit_qualified Q h hp hq T.band_right ?_ (.inl ⟨?_,T.shrink hx⟩)
  · exact le_trans (mul_le_mul_of_nonneg_right (by unfold Scale.z
                                                   linarith only [T.ξ_pos,T.ξ_le]) T.Z_pos.le) hs
  · rw [abs_of_pos T.gate_pos']
    linarith only [T.gate_le,T.real_pos]

theorem path_to (hf : T.Fine) (hx : NearZero T.r T.w₀ x)
    (h : B.Front m B.y (-T.gate) x g) (hs : -4*T.z*T.Z ≤ g) :
    PathTo T B B m B.y x g := by
  obtain ⟨l,hl,hl'⟩ := Q.complete_left (hf.prescribed hx)
  obtain ⟨i,k,w,hk,⟨p,hp,rfl,rfl⟩,he⟩ := h.split Q.sampled T.mFourth T.neg_height
    (by linarith only [Q.room.left,T.real_pos]) T.band_left.order
  refine ⟨i,k,p,hk,Q.qualifies_left hk hp hl ?_ hx,rfl,he⟩
  simp only [penalty,ite_true,zero_mul]
  linarith only [he,hs,hl',mul_pos T.z_pos T.Z_pos]

theorem path_from (hf : T.Fine) (hx : NearZero T.r T.w₀ x)
    (h : B.Back B.y T.gate x g) (hs : -T.z*T.Z ≤ g) :
    PathFrom T B B B.y x g := by
  obtain ⟨l,hl,hl'⟩ := Q.complete_right (hf.prescribed hx)
  obtain ⟨i,w,k,⟨p,hp,rfl,rfl⟩,hk,he⟩ := h.split Q.sampled T.height T.pFourth
    T.band_right.order (by linarith only [Q.room.right,T.real_pos])
  exact ⟨k,p,hk,Q.qualifies_right hl hp hk
    (by linarith only [he,hs,hl',mul_pos T.z_pos T.Z_pos]) hx,he⟩

end Seed

end
end KPZ.Matching
