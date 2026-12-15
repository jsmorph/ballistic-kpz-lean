module

public import KPZ.Matching.Change

@[expose] public section

namespace KPZ.Matching

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Response Response.Coordinates Response.Coordinates.Band
open Response.Coordinates.Geometry

open ShortRows

variable {N : ℝ≥0} {T : Scale} {A B : World N} {P : Seed T A} {Q : Seed T B}
    {s : Row → ℝ} {y z : Input} {a b ε : ℝ} {i j x : ℤ} {m : Bool}

namespace Scale

structure Request (T : Scale) (ε : ℝ) (x : ℤ) : Prop where
  le : T.t ≤ ε
  small : ε ≤ T.z
  bound : NearZero T.r (T.μ.δ T.Q ε/4) x
  slack : 16*T.s ≤ T.μ.δ T.Q ε

theorem Fine.central (h : T.Fine) : T.Request T.t 0 := by
  refine ⟨le_rfl,T.t_z,?_,h.move⟩
  unfold NearZero
  rw [Int.cast_zero,abs_zero]
  exact mul_nonneg (div_nonneg (T.μ.positive T.Q_one T.t_pos T.t_one).le (by norm_num)) T.W_pos.le

theorem Fine.prescribed (h : T.Fine) (hx : NearZero T.r T.w₀ x) :
    T.Request T.z x :=
  ⟨T.t_z,le_rfl,hx.mono T.pos (by
    change T.w₀ ≤ T.δ/4
    linarith only [T.gate_pos,h.gateway]),h.transfer⟩

namespace Request

variable (h : T.Request ε x)
include h

theorem τ : T.τ ≤ ε := T.τ_t.trans h.le
theorem one : ε ≤ 1 := h.small.trans T.z_one
theorem near : NearZero T.r T.Q x := h.bound.mono T.pos (by
  linarith only [T.Q_one,T.μ.small T.Q_one (T.tiny.trans_le h.τ) h.one])
theorem time : T.gate ≤ T.μ.δ T.Q ε*T.r :=
  mul_le_mul_of_nonneg_right (by linarith only [T.small,T.fine,h.slack,T.s_pos]) T.real_pos.le

theorem shift (m : Bool) : |(x:ℝ)-site m| ≤ T.μ.δ T.Q ε*T.W := by
  have hh : |(site m:ℝ)| ≤ T.τ*T.W := by
    cases m
    · simpa [site] using (show 0 ≤ T.τ*T.W from le_trans zero_le_one T.width)
    · simpa [site] using T.width
  have hs := mul_le_mul_of_nonneg_right h.slack T.W_pos.le
  have ht := mul_le_mul_of_nonneg_right T.τ_s T.W_pos.le
  have hx := h.bound
  unfold NearZero at hx
  linarith only [abs_sub (x:ℝ) (site m:ℝ),hx,hh,hs,ht,abs_nonneg (site m:ℝ)]

end Request

end Scale

theorem loop (hl : RegularOn T y) (hx : T.Request ε x) :
    ∃ g, Leg y (-T.gate) T.gate x x g ∧ -ε*T.Z ≤ g := by
  obtain ⟨l,h,h'⟩ := bounded_of_connect (hl.loop T.Q_one T.Q_le hx.τ hx.one
    ⟨T.neg_height,T.height,by linarith only [T.gate_le,T.real_pos],
      by linarith only [T.gate_pos'],by linarith only [T.gate_le,T.real_pos]⟩
    (mul_le_mul_of_nonneg_right T.window T.real_pos.le) hx.time hx.near)
  exact ⟨l,h.leg,h'⟩

namespace Seed

variable (Q : Seed T B)

theorem connect_left (m : Bool) (hx : T.Request ε x) :
    ∃ g, Bounded B.y T.r T.D (-(T.r:ℝ)/2) (-T.gate) (Q.exit m).pos x g ∧
      (Q.exit m).gain-ε*T.Z ≤ g := by
  have hs := T.μ.positive T.Q_one (T.tiny.trans_le hx.τ) hx.one
  have hi := (Q.exit m).site_bound.mono T.pos (T.M_B.trans T.B_Q)
  obtain ⟨g,h,h'⟩ := bounded_of_connect (Q.localRows.perturb T.Q_one T.Q_le hx.τ hx.one
    ⟨T.mHalf,T.zero,by linarith only [T.real_pos],by linarith only [T.real_pos],
      by linarith only [T.real_pos]⟩
    ⟨T.mHalf,T.neg_height,by linarith only [T.real_pos],by linarith only [T.real_pos,T.gate_le],
      by linarith only [T.real_pos,T.gate_pos']⟩
    (by linarith only [T.real_pos]) (by linarith only [T.real_pos,T.gate_le])
    (by rw [sub_self,abs_zero]; exact (mul_pos hs T.real_pos).le)
    (by rw [sub_zero,abs_neg,abs_of_pos T.gate_pos']; exact hx.time)
    hi ((site_near m).mono T.pos T.Q_one) hi hx.near
    (by rw [sub_self,abs_zero]; exact (mul_pos hs T.W_pos).le) (hx.shift m)
    (Q.exit m).last (Q.exit m).finish)
  exact ⟨g,h.mono T.pos (by unfold Scale.D; linarith),h'⟩

theorem connect_right (hx : T.Request ε x) :
    ∃ g, Bounded B.y T.r T.D T.gate ((T.r:ℝ)/2) x Q.lower.pos g ∧
      Q.lower.gain-ε*T.Z ≤ g := by
  have hs := T.μ.positive T.Q_one (T.tiny.trans_le hx.τ) hx.one
  have hi := Q.lower.site_bound.mono T.pos (T.M_B.trans T.B_Q)
  obtain ⟨g,h,h'⟩ := bounded_of_connect (Q.localRows.perturb T.Q_one T.Q_le hx.τ hx.one
    ⟨T.zero,T.pHalf,by linarith only [T.real_pos],by linarith only [T.real_pos],
      by linarith only [T.real_pos]⟩
    ⟨T.height,T.pHalf,by linarith only [T.real_pos,T.gate_pos'],
      by linarith only [T.real_pos,T.gate_le],by linarith only [T.real_pos]⟩
    (by linarith only [T.real_pos]) (by linarith only [T.real_pos,T.gate_le])
    (by rw [sub_zero,abs_of_pos T.gate_pos']; exact hx.time)
    (by rw [sub_self,abs_zero]; exact (mul_pos hs T.real_pos).le)
    ((site_near false).mono T.pos T.Q_one) hi hx.near hi (hx.shift false)
    (by rw [sub_self,abs_zero]; exact (mul_pos hs T.W_pos).le) Q.lower.first rfl)
  exact ⟨g,h.mono T.pos (by unfold Scale.D; linarith),h'⟩

end Seed

namespace Seed

variable (Q : Seed T B)

include Q

theorem original_left (m : Bool) (hx : T.Request ε x) :
    ∃ g, B.Front m B.y (-T.gate) x g ∧ -4*ε*T.Z ≤ g := by
  obtain ⟨g,h,h'⟩ := Q.connect_left m hx
  have he := (Q.exit m).front.extend h.leg Q.sampled T.mHalf T.neg_height
    (by linarith only [Q.room.left,T.real_pos]) (by linarith only [T.gate_le,T.real_pos])
  exact ⟨_,he,by linarith only [h',(abs_le.mp (Q.up_bound m)).1,
    mul_le_mul_of_nonneg_right hx.τ T.Z_pos.le]⟩

theorem original_right (hx : T.Request ε x) :
    ∃ g, B.Back B.y T.gate x g ∧ -ε*T.Z ≤ g := by
  obtain ⟨g,h,h'⟩ := Q.connect_right hx
  have he := Q.lower.back.extend h.leg Q.sampled T.height T.pHalf
    (by linarith only [T.gate_le,T.real_pos]) (by linarith only [Q.room.right,T.real_pos])
  exact ⟨_,he,by linarith only [h']⟩

end Seed

def leftGain (s : Row → ℝ) := s .negOuter+s .negInner
def rightGain (s : Row → ℝ) := s .posInner+s .posOuter

namespace Change

variable (E : Change P Q s y z)
include E

theorem left (m : Bool) (hx : T.Request ε x) :
    ∃ g, A.Front m z (-T.gate) x g ∧ (leftGain s-6*ε)*T.Z ≤ g := by
  obtain ⟨c,hc,he⟩ := Q.connect_left m hx
  obtain ⟨p,hp,hp',rfl,hb⟩ := hc
  have h := E.fromInner (by linarith only [T.real_pos] : -(T.r:ℝ) ≤ -(T.r:ℝ)/2)
    (by linarith only [T.gate_pos',T.real_pos] : -T.gate ≤ T.r) (.inl le_rfl) hp hb
  rw [← E.center le_rfl (by linarith only [T.gate_pos',T.real_pos] : -T.gate ≤ (T.r:ℝ)/2)] at h
  obtain ⟨_,hf,hg⟩ := E.incoming m
  refine ⟨_,hf.extend ⟨p,h,hp',rfl⟩ E.new T.mHalf T.neg_height
    (by linarith only [P.room.left,T.real_pos]) (by linarith only [T.gate_le,T.real_pos]),?_⟩
  unfold leftGain
  linarith only [he,hg,mul_le_mul_of_nonneg_right hx.le T.Z_pos.le]

theorem right (hx : T.Request ε x) :
    ∃ g, A.Back z T.gate x g ∧ (rightGain s-3*ε)*T.Z ≤ g := by
  obtain ⟨c,hc,he⟩ := Q.connect_right hx
  obtain ⟨p,hp,hp',rfl,hb⟩ := hc
  have h := E.fromInner (by linarith only [T.real_pos,T.gate_pos'] : -(T.r:ℝ) ≤ T.gate)
    (by linarith only [T.real_pos] : (T.r:ℝ)/2 ≤ T.r) (.inr le_rfl) hp hb
  rw [← E.center (by linarith only [T.gate_pos',T.real_pos] : -(T.r:ℝ)/2 ≤ T.gate) le_rfl] at h
  obtain ⟨_,hf,hg⟩ := E.outgoing
  refine ⟨_,hf.extend ⟨p,h,hp',rfl⟩ E.new T.height T.pHalf
    (by linarith only [T.gate_le,T.real_pos]) (by linarith only [P.room.right,T.real_pos]),?_⟩
  unfold rightGain
  linarith only [he,hg,mul_le_mul_of_nonneg_right hx.le T.Z_pos.le]

theorem comparison (m : Bool) :
    A.level m + (leftGain s+rightGain s-10*T.t)*T.Z ≤ Geometry.value (A.J m) N A.c z := by
  obtain ⟨a,ha,ha'⟩ := E.left m E.fine.central
  obtain ⟨b,hb,hb'⟩ := E.right E.fine.central
  obtain ⟨d,hd,hd'⟩ := loop E.localRows E.fine.central
  have hu : A.first ≤ -T.gate := by linarith only [P.room.left,T.gate_le,T.real_pos]
  have hv : T.gate ≤ A.last := by linarith only [P.room.right,T.gate_le,T.real_pos]
  have hc := hd.read_eq (E.center (by linarith only [T.gate_le,T.real_pos] :
    -(T.r:ℝ)/2 ≤ -T.gate) (by linarith only [T.gate_le,T.real_pos] :
      T.gate ≤ (T.r:ℝ)/2)).symm
  have hf := ha.extend hc E.new T.neg_height T.height hu (by linarith only [T.gate_pos'])
  obtain ⟨i,hi,w,hw,he,_⟩ := hf.finish hb E.new T.height
    (by linarith only [hu,T.gate_pos']) hv
  have hs := Geometry.upper E.new (horizons_start _ _ _) (horizons_subset _ _ _ T.zero)
    (horizons_stop _ _ _) (neg_nonpos.mp P.fits.1) (sub_nonneg.mp P.fits.2) hi hw
  linarith only [ha',hb',hd',he,hs]

end Change

end
end KPZ.Matching
