module

public import KPZ.Matching.Budget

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

theorem Scale.GD (T : Scale) : T.G ≤ T.D :=
  by linarith only [T.Q_ge,T.D_ge]

theorem Scale.Fine.motion_length (h : T.Fine) :
    T.gate ≤ T.μ.δ T.Q T.s*T.r :=
  mul_le_mul_of_nonneg_right (by linarith only [T.small,T.e_pos,h.motion]) T.real_pos.le

theorem short_piece {w : List Move} (hf : T.Fine) (hy : RegularOn T y)
    (ha : Span T.S T.r a b) (hv : b-a ≤ T.gate)
    (h : Segment (read y a b) i w) (hb : Boxed T.r T.G i w)
    (hc : -21*T.F*T.Z ≤ earned a b w) :
    earned a b w ≤ T.s*T.Z ∧ |(endpoint i w:ℝ)-i| ≤ T.s*T.W := by
  have hl : -T.Q*T.Z ≤ earned a b w :=
    le_trans (mul_le_mul_of_nonneg_right
      (by linarith only [T.fee,T.chain']) T.Z_pos.le) hc
  have hu := Or.inl (b := NearZero T.r T.Q (endpoint i w)) (hb.start.mono T.pos T.Q_ge)
  exact ⟨hy.short T.Q_one T.Q_le T.τ_s T.s_one ha (hv.trans hf.motion_length) h hu,
    hy.motion T.Q_one T.Q_le T.τ_s T.s_one ha (hv.trans hf.motion_length) h hu hl⟩

namespace Middle

variable (M : Middle T y) (I : Incoming P Q s y m M.x g) (O : Outgoing P Q s y M.stop l)

theorem inside_left (E : Change P Q s y z) (hs : -20*T.F*T.Z ≤ I.tail+M.beginCost) :
    Bounded y T.r T.G I.inner.v (-T.gate) I.inner.z M.x I.tail ∧
    Boxed T.r T.G M.x M.p ∧ M.beginCost ≤ T.s*T.Z ∧
    |(endpoint M.x M.p:ℝ)-M.x| ≤ T.s*T.W := by
  obtain ⟨w,hw,he,hg⟩ := I.middle
  have hm := M.left
  rw [← he] at hm
  have hh := E.oldSound.concat I.inner.right.cut T.neg_height T.zero
    (I.inner.stop.trans T.after) (by linarith only [T.gate_pos']) hw hm
  have hh' : -20*T.F*T.Z ≤ earned I.inner.v 0 (w++M.p) := by
    rw [earned_append _ (-T.gate) _ _ _,hg]
    exact hs
  have hb := parts (compact_range E.localRows
    ⟨I.inner.right.cut,T.zero,by linarith only [I.inner.right.low,T.real_pos],
      by linarith only [I.inner.stop,T.real_pos],by linarith only [T.real_pos]⟩
    hh (.inl I.inner.right.site) hh')
  have hp := hb.2
  rw [he] at hp
  refine ⟨⟨w,hw,he,hg,hb.1⟩,hp,short_piece E.fine E.localRows
    ⟨T.neg_height,T.zero,by linarith only [T.gate_le,T.real_pos],
      by linarith only [T.gate_pos'],by linarith only [T.real_pos]⟩
    (by linarith only) M.left hp ?_⟩
  change _ ≤ M.beginCost
  linarith only [I.tail_cap E,hs]

theorem inside_right (E : Change P Q s y z) (hs : -20*T.F*T.Z ≤ M.endCost+O.head) :
    Bounded y T.r T.G T.gate O.inner.u M.stop O.inner.x O.head ∧
    Boxed T.r T.G M.a M.q ∧ M.endCost ≤ T.s*T.Z ∧
    |(M.stop:ℝ)-M.a| ≤ T.s*T.W := by
  obtain ⟨w,hw,he,hg⟩ := O.middle
  have hh := E.oldSound.concat T.zero T.height O.inner.left.cut T.gate_pos'.le
    (T.before.trans O.inner.start) M.right hw
  have hh' : -20*T.F*T.Z ≤ earned 0 O.inner.u (M.q++w) := by
    rw [earned_append _ T.gate _ _ _,hg]
    exact hs
  have he' : endpoint M.a (M.q++w) = O.inner.x := (endpoint_append ..).trans he
  have hb := parts (compact_range E.localRows
    ⟨T.zero,O.inner.left.cut,by linarith only [T.real_pos],
      by linarith only [O.inner.start,T.real_pos],by linarith only [O.inner.left.high,T.real_pos]⟩
    hh (.inr (by rw [he']; exact O.inner.left.site)) hh')
  refine ⟨⟨w,hw,he,hg,hb.2⟩,hb.1,short_piece E.fine E.localRows
    ⟨T.zero,T.height,by linarith only [T.real_pos],T.gate_pos'.le,
      by linarith only [T.gate_le,T.real_pos]⟩ (by linarith only) M.right hb.1 ?_⟩
  change _ ≤ M.endCost
  linarith only [O.head_cap E,hs]

end Middle

end
end KPZ.Matching
