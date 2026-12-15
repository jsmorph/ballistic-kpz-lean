module

public import KPZ.Matching.Inside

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

theorem compact_split {d : ℝ}
    (hy : RegularOn T y) (hz : Coarse.Sound T.S y)
    (ha : Span T.S T.r a d) (hb : b ∈ T.S) (hab : a ≤ b) (hbd : b ≤ d)
    (h : Leg y a b x i g) (h' : Leg y b d i j l)
    (hx : NearZero T.r T.B x ∨ NearZero T.r T.B j)
    (hg : -20*T.F*T.Z ≤ g+l) :
    Bounded y T.r T.G a b x i g ∧ Bounded y T.r T.G b d i j l := by
  obtain ⟨p,hp,rfl,rfl⟩ := h
  obtain ⟨q,hq,rfl,rfl⟩ := h'
  have hh := hz.concat ha.left hb ha.right hab hbd hp hq
  rw [← endpoint_append] at hx
  rw [← earned_append] at hg
  obtain ⟨h₁,h₂⟩ := parts (compact_range hy ha hh hx hg)
  exact ⟨⟨p,hp,rfl,rfl,h₁⟩,⟨q,hq,rfl,rfl,h₂⟩⟩

theorem Scale.band_left (T : Scale) : Span T.S T.r (-(T.r:ℝ)/4) (-T.gate) :=
  ⟨T.mFourth,T.neg_height,by linarith only [T.real_pos],by linarith only [T.gate_le,T.real_pos],
    by linarith only [T.gate_pos',T.real_pos]⟩

theorem Scale.band_right (T : Scale) : Span T.S T.r T.gate ((T.r:ℝ)/4) :=
  ⟨T.height,T.pFourth,by linarith only [T.gate_pos',T.real_pos],
    by linarith only [T.gate_le,T.real_pos],by linarith only [T.real_pos]⟩

theorem Incoming.retain (I : Incoming P Q s y m x g) (E : Change P Q s y z)
    (h : I.link z) (hs : -20*T.F*T.Z ≤ I.tail) :
    ∃ i u v w, A.Front m z (-(T.r:ℝ)/4) i u ∧
      Bounded y T.r T.G I.inner.v (-(T.r:ℝ)/4) I.inner.z i v ∧
      Bounded y T.r T.G (-(T.r:ℝ)/4) (-T.gate) i x w ∧ g = u+w ∧ I.tail = v+w := by
  obtain ⟨k,f,r,t,hf,hr,ht,he,he'⟩ := h
  have hu : -(T.r:ℝ)/2 ≤ -(T.r:ℝ)/4 := by linarith only [T.real_pos]
  obtain ⟨i,c,w,hc,hw,he''⟩ := ht.split E.oldSound T.mHalf T.mFourth T.neg_height
    hu T.band_left.order
  have hj := hr.concat hc E.oldSound I.inner.right.cut T.mHalf T.mFourth I.inner.stop hu
  have hz := hc.read_eq (E.center le_rfl (by linarith only [T.real_pos])).symm
  obtain ⟨hv,hw'⟩ := compact_split E.localRows E.oldSound
    ⟨I.inner.right.cut,T.neg_height,by linarith only [I.inner.right.low,T.real_pos],
      I.inner.stop.trans T.after,T.band_left.high⟩
    T.mFourth (I.inner.stop.trans hu) T.band_left.order hj hw
    (.inl I.inner.right.site) (by linarith only [he',he'',hs])
  exact ⟨i,_,_,_,hf.extend hz E.new T.mHalf T.mFourth
    (by linarith only [P.room.left,T.real_pos]) hu,hv,hw',
    by linarith only [he,he''], by linarith only [he',he'']⟩

theorem Outgoing.retain (I : Outgoing P Q s y x g) (E : Change P Q s y z)
    (h : I.link z) (hs : -20*T.F*T.Z ≤ I.head) :
    ∃ i u v w, A.Back z ((T.r:ℝ)/4) i u ∧
      Bounded y T.r T.G ((T.r:ℝ)/4) I.inner.u i I.inner.x v ∧
      Bounded y T.r T.G T.gate ((T.r:ℝ)/4) x i w ∧ g = w+u ∧ I.head = w+v := by
  obtain ⟨k,f,r,t,hf,hr,ht,he,he'⟩ := h
  have hu : (T.r:ℝ)/4 ≤ (T.r:ℝ)/2 := by linarith only [T.real_pos]
  obtain ⟨i,w,c,hw,hc,he''⟩ := ht.split E.oldSound T.height T.pFourth T.pHalf
    T.band_right.order hu
  have hj := hc.concat hr E.oldSound T.pFourth T.pHalf I.inner.left.cut hu I.inner.start
  have hz := hc.read_eq (E.center (by linarith only [T.real_pos]) le_rfl).symm
  obtain ⟨hw',hv⟩ := compact_split E.localRows E.oldSound
    ⟨T.height,I.inner.left.cut,T.band_right.low,T.before.trans I.inner.start,
      by linarith only [I.inner.left.high,T.real_pos]⟩
    T.pFourth T.band_right.order (hu.trans I.inner.start) hw hj
    (.inr I.inner.left.site) (by linarith only [he',he'',hs])
  exact ⟨i,_,_,_,hf.extend hz E.new T.pFourth T.pHalf hu
    (by linarith only [P.room.right,T.real_pos]),hv,hw',
    by linarith only [he,he''], by linarith only [he',he'']⟩

end
end KPZ.Matching
