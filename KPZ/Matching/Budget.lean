module

public import KPZ.Matching.Location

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

theorem Leg.mk {w : List Move} (h : Segment (read y a b) i w) :
    Leg y a b i (endpoint i w) (earned a b w) := ⟨w,h,rfl,rfl⟩

theorem Scale.fee (T : Scale) : 21*T.F ≤ T.P := by
  unfold Scale.P; linarith only [T.F_pos]

theorem parts {x : ℤ} {p q : List Move} (h : Boxed T.r T.G x (p++q)) :
    Boxed T.r T.G x p ∧ Boxed T.r T.G (endpoint x p) q := by
  constructor
  · rintro z ⟨l,r,hp,rfl⟩
    exact h ⟨l,r++q,by rw [hp,List.append_assoc],rfl⟩
  · rintro z ⟨l,r,hq,rfl⟩
    exact h ⟨p++l,r,by rw [hq,List.append_assoc],endpoint_append ..⟩

theorem compact_range {w : List Move} (hy : RegularOn T y)
    (ha : Span T.S T.r a b) (hw : Segment (read y a b) x w)
    (hx : NearZero T.r T.B x ∨ NearZero T.r T.B (endpoint x w))
    (hg : -20*T.F*T.Z ≤ earned a b w) : Boxed T.r T.G x w := by
  apply hy.range T.P_one T.P_K ha hw
  · exact hx.imp (fun h => h.mono T.pos T.chain) (fun h => h.mono T.pos T.chain)
  · exact le_trans (mul_le_mul_of_nonneg_right
      (by linarith only [T.fee,T.F_pos]) T.Z_pos.le) hg

theorem Incoming.boxed (I : Incoming P Q s y m x g) (E : Change P Q s y z)
    (h : -20*T.F*T.Z ≤ I.tail) :
    Bounded y T.r T.G I.inner.v (-T.gate) I.inner.z x I.tail := by
  obtain ⟨w,hw,he,hs⟩ := I.middle
  exact ⟨w,hw,he,hs,compact_range E.localRows
    ⟨I.inner.right.cut,T.neg_height,by linarith only [I.inner.right.low,T.real_pos],
      I.inner.stop.trans T.after,by linarith only [T.gate_pos',T.real_pos]⟩
    hw (.inl I.inner.right.site) (hs.symm ▸ h)⟩

theorem Outgoing.boxed (O : Outgoing P Q s y x g) (E : Change P Q s y z)
    (h : -20*T.F*T.Z ≤ O.head) :
    Bounded y T.r T.G T.gate O.inner.u x O.inner.x O.head := by
  obtain ⟨w,hw,he,hs⟩ := O.middle
  exact ⟨w,hw,he,hs,compact_range E.localRows
    ⟨T.height,O.inner.left.cut,by linarith only [T.gate_pos',T.real_pos],
      T.before.trans O.inner.start,by linarith only [O.inner.left.high,T.real_pos]⟩
    hw (.inr (by rw [he]; exact O.inner.left.site)) (hs.symm ▸ h)⟩

namespace Middle

variable (M : Middle T y)

def beginCost := earned (-T.gate) 0 M.p
def endCost := earned 0 T.gate M.q

variable (I : Incoming P Q s y m M.x g) (O : Outgoing P Q s y M.stop l)

theorem charges (E : Change P Q s y z) (hs : (leftGain s+rightGain s-1)*T.Z ≤ g+M.gain+l) :
    -20*T.F*T.Z ≤ I.gap ∧ -20*T.F*T.Z ≤ O.gap ∧
    -20*T.F*T.Z ≤ I.tail+M.beginCost ∧ -20*T.F*T.Z ≤ M.endCost+O.head := by
  have hl := I.middle.concat (Leg.mk M.left)
    E.oldSound I.inner.right.cut T.neg_height T.zero (I.inner.stop.trans T.after)
    (by linarith only [T.gate_pos'])
  have hr := (Leg.mk M.right).concat O.middle E.oldSound T.zero T.height O.inner.left.cut
    T.gate_pos'.le (T.before.trans O.inner.start)
  have hc : I.tail+M.beginCost ≤ T.F*T.Z := cap E.localRows hl I.inner.right T.zero
    (by linarith only [T.real_pos,I.inner.stop]) (by linarith only [T.real_pos])
  have hd : M.endCost+O.head ≤ T.F*T.Z := cap' E.localRows hr O.inner.left T.zero
    (by linarith only [T.real_pos,O.inner.start]) (by linarith only [T.real_pos])
  have he : T.Z ≤ T.F*T.Z :=
    le_mul_of_one_le_left T.Z_pos.le (by linarith only [T.F_ge,T.B_ge])
  have hk : (M.k:ℝ) ≤ T.Z := M.jump.2.trans (T.score.trans
    (mul_le_of_le_one_left T.Z_pos.le T.τ_one))
  change _ ≤ g+(M.beginCost+M.k+M.endCost)+l at hs
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [hs,he,hk,hc,hd,I.coarse,O.coarse,
    I.gap_cap E,O.gap_cap E,T.Z_pos]

end Middle

end
end KPZ.Matching
