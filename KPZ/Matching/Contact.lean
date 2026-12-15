module

public import KPZ.Matching.Domination

@[expose] public section

namespace KPZ.Matching

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Response Response.Coordinates Response.Coordinates.Band
open Response.Coordinates.Geometry

open ShortRows

variable {ι : Type} {T : Scale} {y z : Input} {a b g s : ℝ} {i j x : ℤ}
    {d : Data ι T.r (T.B-1) T.δ}

structure Contact (T : Scale) {ι : Type} (d : Data ι T.r (T.B-1) T.δ) (a b s : ℝ) where
  u : ℝ
  v : ℝ
  x : ℤ
  z : ℤ
  gain : ℝ
  left : Anchor T T.B u x
  right : Anchor T T.B v z
  start : a ≤ u
  order : u ≤ v
  stop : v ≤ b
  locate : (s-T.H)*T.Z ≤ gain → Located d a b s T.e u v x z gain

namespace Contact

variable (h : Contact T d a b s)

def high := (s-T.H)*T.Z ≤ h.gain

theorem limit : h.gain ≤ (s+T.B)*T.Z := by
  by_cases hh : h.high
  · obtain ⟨i,_,_,_,_,he⟩ := h.locate hh
    apply he.trans
    exact mul_le_mul_of_nonneg_right
      (by linarith only [(abs_le.mp (d.offset_le i)).1,T.e_one]) T.Z_pos.le
  · have hg : h.gain < (s-T.H)*T.Z := lt_of_not_ge hh
    apply hg.le.trans
    exact mul_le_mul_of_nonneg_right
      (by linarith only [T.H_ge,T.L_pos,T.B_ge]) T.Z_pos.le

theorem low (hh : ¬ h.high) : h.gain ≤ (s-T.H)*T.Z := (lt_of_not_ge hh).le

theorem split (ho : Outcome d T.S a b s T.H T.e y z)
    (hl : -2*(T.r:ℝ) ≤ a) (hr : b ≤ 2*(T.r:ℝ)) (hg : Leg z a b i j g) :
    Leg y a b i j g ∨ ∃ h : Contact T d a b s, ∃ p q,
      Leg y a h.u i h.x p ∧ Leg y h.v b h.z j q ∧ g = p+h.gain+q := by
  obtain ⟨w,hw,rfl,rfl⟩ := hg
  rcases ho.trace hw with hy|⟨u,hu,v,hv,h₁,h₂,h₃,x,z',p,f,q,rfl,hp,he,hf,he',hq,hx,hz,hh⟩
  · exact .inl ⟨_,hy,rfl,rfl⟩
  rw [sub_add_cancel] at hx hz
  have hu' : Anchor T T.B u x :=
    ⟨le_rfl,T.B_K,hu,hl.trans h₁,(h₂.trans h₃).trans hr,hx⟩
  have hv' : Anchor T T.B v z' :=
    ⟨le_rfl,T.B_K,hv,(hl.trans h₁).trans h₂,h₃.trans hr,hz⟩
  refine .inr ⟨⟨u,v,x,z',earned u v f,hu',hv',h₁,h₂,h₃,hh⟩,
    _,_,⟨p,hp,he,rfl⟩,⟨q,hq,by rw [endpoint_append,endpoint_append,he,he'],rfl⟩,?_⟩
  rw [earned_append _ v,earned_append _ u]

end Contact

variable {N : ℝ≥0} {A B : World N} {P : Seed T A} {Q : Seed T B}
    {s : Row → ℝ} {m : Bool}

structure Incoming (P : Seed T A) (Q : Seed T B) (s : Row → ℝ) (y : Input)
    (m : Bool) (x : ℤ) (g : ℝ) where
  outer : Contact T P.firstData (-2*T.r) (-T.r) (s .negOuter)
  inner : Contact T Q.secondData (-T.r) (-(T.r:ℝ)/2) (s .negInner)
  outer_high : outer.high
  inner_high : inner.high
  start : ℝ
  gap : ℝ
  tail : ℝ
  front : A.Front m A.y outer.u outer.x start
  short : Leg y outer.v inner.u outer.z inner.x gap
  middle : Leg y inner.v (-T.gate) inner.z x tail
  total : g = start+outer.gain+gap+inner.gain+tail

structure Outgoing (P : Seed T A) (Q : Seed T B) (s : Row → ℝ) (y : Input)
    (x : ℤ) (g : ℝ) where
  outer : Contact T P.fourthData T.r (2*T.r) (s .posOuter)
  inner : Contact T Q.thirdData ((T.r:ℝ)/2) T.r (s .posInner)
  outer_high : outer.high
  inner_high : inner.high
  stop : ℝ
  gap : ℝ
  head : ℝ
  back : A.Back A.y outer.v outer.z stop
  short : Leg y inner.v outer.u inner.z outer.x gap
  middle : Leg y T.gate inner.u x inner.x head
  total : g = head+inner.gain+gap+outer.gain+stop

def Forward (T : Scale) (A : World N) (y : Input) (m : Bool) (x : ℤ) (g c : ℝ) :=
  ∃ k, A.Front m y (-T.gate) x k ∧ g ≤ k+c*T.Z

def Backward (T : Scale) (A : World N) (y : Input) (x : ℤ) (g c : ℝ) :=
  ∃ k, A.Back y T.gate x k ∧ g ≤ k+c*T.Z

theorem Scale.FL (T : Scale) : T.F ≤ T.L := by
  linarith only [T.F_pos,T.P_ge,T.P_K,T.L_ge]

theorem Scale.BL (T : Scale) : T.B ≤ T.L := by
  linarith only [T.F_ge,T.FL]

theorem Scale.lower (T : Scale) : 1 ≤ T.L := T.B_ge.trans T.BL

theorem Scale.large (T : Scale) : T.H = 500*T.L := rfl

theorem Scale.after (T : Scale) : -(T.r:ℝ)/2 ≤ -T.gate :=
  by linarith only [T.gate_le,T.real_pos]

theorem Scale.before (T : Scale) : T.gate ≤ (T.r:ℝ)/2 :=
  by linarith only [T.gate_le,T.real_pos]

theorem Scale.last (T : Scale) : T.gate ≤ 2*(T.r:ℝ) :=
  by linarith only [T.gate_le,T.real_pos]

theorem Change.forward {l c : ℝ} (E : Change P Q s y z)
    (ha : Anchor T T.B a i) (hu : a ≤ -T.gate)
    (hg : Leg y a (-T.gate) i x l) (h : g ≤ l+(c-2*T.F)*T.Z) :
    Forward T A y m x g c := by
  obtain ⟨k,hk,h'⟩ := E.standing.front m ha
  refine ⟨_,hk.extend hg E.old ha.cut T.neg_height
    (by linarith only [P.room.left,T.real_pos,ha.low]) hu,?_⟩
  change -2*T.F*T.Z ≤ k at h'
  linarith only [h,h']

theorem Change.backward {l c : ℝ} (E : Change P Q s y z)
    (ha : Anchor T T.B a i) (hu : T.gate ≤ a)
    (hg : Leg y T.gate a x i l) (h : g ≤ l+(c-2*T.F)*T.Z) :
    Backward T A y x g c := by
  obtain ⟨k,hk,h'⟩ := E.standing.back ha
  refine ⟨_,hk.extend hg E.old T.height ha.cut hu
    (by linarith only [P.room.right,T.real_pos,ha.high]),?_⟩
  change -2*T.F*T.Z ≤ k at h'
  linarith only [h,h']

end
end KPZ.Matching
