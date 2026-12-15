module

public import KPZ.Matching.Motion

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

theorem Incoming.rejoin (I : Incoming P Q s y m x g) (E : Change P Q s y z)
    (hs : -20*T.F*T.Z ≤ I.gap)
    (ha : a ∈ T.S) (ha₁ : -(T.r:ℝ)/4 ≤ a) (ha₂ : a ≤ -T.gate)
    (hb : b ∈ T.S) (hb₁ : -(T.r:ℝ)/4 ≤ b) (hb₂ : b ≤ 0)
    (ht : |b-a| ≤ T.gate) (hj : NearZero T.r T.G j) (hij : |(j:ℝ)-i| ≤ 4*T.s*T.W)
    (h : Bounded y T.r T.G I.inner.v a I.inner.z i l) :
    ∃ n u, B.SafeFront n T.r T.D b j u ∧
      g+penalty T m n*T.Z+l ≤ u+(leftGain s+10*T.t)*T.Z+I.tail := by
  obtain ⟨n,hu,hx,hg⟩ := I.locate E hs
  obtain ⟨w,hw,he,hl,hw'⟩ := h
  have hr := I.inner.start.trans I.inner.order
  have hm := E.toInner hr (by linarith only [ha₂,T.real_pos,T.gate_pos']) (.inl ha₂)
    hw (hw'.mono T.pos T.GD)
  have hi := hw'.finish.mono T.pos T.Q_ge
  rw [he] at hi
  obtain ⟨f,hf,hf'⟩ := bounded_of_connect (Q.localRows.perturb
    T.Q_one T.Q_le T.τ_t T.t_one
    ⟨I.inner.right.cut,ha,by linarith only [T.real_pos,hr],
      by linarith only [ha₁,I.inner.stop,T.real_pos],
      by linarith only [ha₂,T.real_pos,T.gate_pos']⟩
    ⟨T.mHalf,hb,by linarith only [T.real_pos],by linarith only [T.real_pos,hb₁],
      by linarith only [T.real_pos,hb₂]⟩
    (by linarith only [I.inner.stop,T.real_pos,ha₁]) (by linarith only [hb₁,T.real_pos])
    (by rw [abs_of_nonneg (sub_nonneg.mpr I.inner.stop)]
        exact hu.trans (mul_le_mul_of_nonneg_right E.fine.near T.real_pos.le))
    (ht.trans E.fine.central.time)
    (hw'.start.mono T.pos T.Q_ge) hi
    ((Q.exit n).site_bound.mono T.pos (T.M_B.trans T.B_Q)) (hj.mono T.pos T.Q_ge)
    (by rw [abs_sub_comm]; exact hx.trans (mul_le_mul_of_nonneg_right E.fine.near T.W_pos.le))
    (hij.trans (mul_le_mul_of_nonneg_right (by linarith only [T.s_pos,E.fine.move]) T.W_pos.le))
    hm he)
  have hf₀ := hf.mono T.pos (show T.μ.C T.Q ≤ T.D from by unfold Scale.D; linarith only)
  refine ⟨n,_,(Q.exit n).safe.extend hf₀ Q.sound T.m8 T.mHalf hb
    (by linarith only [T.real_pos]) (by linarith only [T.real_pos,hb₁]),?_⟩
  rw [hl] at hf'
  linarith only [hg,hf',(abs_le.mp (Q.up_bound n)).1,
    mul_le_mul_of_nonneg_right T.τ_t T.Z_pos.le]

theorem Outgoing.rejoin (O : Outgoing P Q s y x g) (E : Change P Q s y z)
    (hs : -20*T.F*T.Z ≤ O.gap)
    (ha : a ∈ T.S) (ha₁ : T.gate ≤ a) (ha₂ : a ≤ (T.r:ℝ)/4)
    (hb : b ∈ T.S) (hb₁ : 0 ≤ b) (hb₂ : b ≤ (T.r:ℝ)/4)
    (ht : |b-a| ≤ T.gate) (hj : NearZero T.r T.G j) (hij : |(j:ℝ)-i| ≤ 4*T.s*T.W)
    (h : Bounded y T.r T.G a O.inner.u i O.inner.x l) :
    ∃ u, B.SafeBack T.r T.D b j u ∧
      g+l ≤ u+(rightGain s+8*T.t)*T.Z+O.head := by
  obtain ⟨hu,hx,hg⟩ := O.locate E hs
  obtain ⟨w,hw,he,hl,hw'⟩ := h
  have hr := O.inner.order.trans O.inner.stop
  have hm := E.toInner (by linarith only [ha₁,T.real_pos,T.gate_pos']) hr (.inr ha₁)
    hw (hw'.mono T.pos T.GD)
  have hi := hw'.finish.mono T.pos T.Q_ge
  rw [he] at hi
  obtain ⟨f,hf,hf'⟩ := bounded_of_connect (Q.localRows.perturb
    T.Q_one T.Q_le T.τ_t T.t_one
    ⟨ha,O.inner.left.cut,by linarith only [ha₁,T.real_pos,T.gate_pos'],
      by linarith only [ha₂,O.inner.start,T.real_pos],by linarith only [T.real_pos,hr]⟩
    ⟨hb,T.pHalf,by linarith only [T.real_pos,hb₁],by linarith only [T.real_pos,hb₂],
      by linarith only [T.real_pos]⟩
    (by linarith only [O.inner.start,T.real_pos,ha₂]) (by linarith only [hb₂,T.real_pos])
    (ht.trans E.fine.central.time)
    (by rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr O.inner.start)]
        exact hu.trans (mul_le_mul_of_nonneg_right E.fine.near T.real_pos.le))
    (hw'.start.mono T.pos T.Q_ge) hi (hj.mono T.pos T.Q_ge)
    (Q.lower.site_bound.mono T.pos (T.M_B.trans T.B_Q))
    (hij.trans (mul_le_mul_of_nonneg_right (by linarith only [T.s_pos,E.fine.move]) T.W_pos.le))
    (by rw [abs_sub_comm]; exact hx.trans (mul_le_mul_of_nonneg_right E.fine.near T.W_pos.le))
    hm he)
  have hf₀ := hf.mono T.pos (show T.μ.C T.Q ≤ T.D from by unfold Scale.D; linarith only)
  refine ⟨_,Q.lower.safe.extend hf₀ Q.sound hb T.pHalf T.p8
    (by linarith only [T.real_pos,hb₂]) (by linarith only [T.real_pos]),?_⟩
  rw [hl] at hf'
  linarith only [hg,hf']

end
end KPZ.Matching
