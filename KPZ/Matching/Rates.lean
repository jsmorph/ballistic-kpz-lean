module

public import KPZ.Matching.AllRows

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

theorem gap_motion (E : Change P Q s y z) (ha : Anchor T T.B a i)
    (hb : Anchor T T.B b j) (hab : a ≤ b) (ht : b-a ≤ 2*T.e*T.r)
    (hg : Leg y a b i j g) (hl : -20*T.F*T.Z ≤ g) :
    g ≤ T.s*T.Z ∧ |(j:ℝ)-i| ≤ T.s*T.W := by
  obtain ⟨w,hw,rfl,rfl⟩ := hg
  have h : Span T.S T.r a b :=
    ⟨ha.cut,hb.cut,by linarith only [ha.low,T.real_pos],hab,
      by linarith only [hb.high,T.real_pos]⟩
  have ht' := ht.trans (mul_le_mul_of_nonneg_right
    (show 2*T.e ≤ T.μ.δ T.Q T.s by linarith only [E.fine.motion,T.e_pos]) T.real_pos.le)
  have hs := ha.site.mono T.pos T.B_Q
  have hh : -T.Q*T.Z ≤ earned a b w := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ T.Z_pos.le) hl
    have hp : 20*T.F ≤ T.P := by unfold Scale.P; linarith only [T.F_pos]
    linarith only [T.chain',hp]
  exact ⟨E.localRows.short T.Q_one T.Q_le T.τ_s T.s_one h ht' hw (.inl hs),
    E.localRows.motion T.Q_one T.Q_le T.τ_s T.s_one h ht' hw (.inl hs) hh⟩

theorem Scale.gap_eq (h₁ : |(i:ℝ)-T.sign m| ≤ T.e*T.W)
    (h₂ : |(j:ℝ)-T.sign n| ≤ T.e*T.W) (h₃ : |(j:ℝ)-i| ≤ T.s*T.W) : m = n := by
  have ht := mul_le_mul_of_nonneg_right T.fine T.W_pos.le
  have hs := mul_le_mul_of_nonneg_right (T.short.trans (T.t_z.trans T.z_le)) T.W_pos.le
  rcases abs_le.mp h₁ with ⟨hl,hr⟩
  rcases abs_le.mp h₂ with ⟨hl',hr'⟩
  rcases abs_le.mp h₃ with ⟨hb,ha⟩
  cases m <;> cases n
  · rfl
  · linarith only [T.sign_gap,T.W_pos,ht,hs,hr,hl',ha]
  · linarith only [T.sign_gap,T.W_pos,ht,hs,hl,hr',hb]
  · rfl

theorem Scale.ratio (T : Scale) : T.B*T.Z ≤ T.F*T.Z :=
  mul_le_mul_of_nonneg_right (by linarith only [T.F_ge]) T.Z_pos.le

namespace Incoming

variable (I : Incoming P Q s y m x g)

theorem coarse : g ≤ (leftGain s+4*T.F)*T.Z + I.gap + I.tail := by
  have hc : I.start ≤ 2*T.F*T.Z := P.front_cap I.outer.left I.front
  unfold leftGain
  linarith only [hc,I.total,I.outer.limit,I.inner.limit,T.ratio]

theorem gap_cap (E : Change P Q s y z) : I.gap ≤ T.F*T.Z :=
  cap E.localRows I.short I.outer.right I.inner.left.cut
    (I.outer.stop.trans I.inner.start) I.inner.left.high

theorem tail_cap (E : Change P Q s y z) : I.tail ≤ T.F*T.Z :=
  cap E.localRows I.middle I.inner.right T.neg_height (I.inner.stop.trans T.after)
    (by linarith only [T.gate_pos',T.real_pos])

theorem lower (E : Change P Q s y z) (hs : (leftGain s-1)*T.Z ≤ g) :
    -20*T.F*T.Z ≤ I.gap ∧ -20*T.F*T.Z ≤ I.tail := by
  have ht : T.Z ≤ T.F*T.Z :=
    le_mul_of_one_le_left T.Z_pos.le (by linarith only [T.F_ge,T.B_ge])
  constructor
  · linarith only [hs,ht,I.coarse,I.tail_cap E,T.Z_pos]
  · linarith only [hs,ht,I.coarse,I.gap_cap E,T.Z_pos]

end Incoming

namespace Outgoing

variable (O : Outgoing P Q s y x g)

theorem coarse : g ≤ (rightGain s+4*T.F)*T.Z + O.gap + O.head := by
  have hc : O.stop ≤ 2*T.F*T.Z := P.back_cap O.outer.right O.back
  unfold rightGain
  linarith only [hc,O.total,O.outer.limit,O.inner.limit,T.ratio]

theorem gap_cap (E : Change P Q s y z) : O.gap ≤ T.F*T.Z :=
  cap E.localRows O.short O.inner.right O.outer.left.cut
    (O.inner.stop.trans O.outer.start) O.outer.left.high

theorem head_cap (E : Change P Q s y z) : O.head ≤ T.F*T.Z :=
  cap' E.localRows O.middle O.inner.left T.height (T.before.trans O.inner.start)
    (by linarith only [T.gate_pos',T.real_pos])

theorem lower (E : Change P Q s y z) (hs : (rightGain s-1)*T.Z ≤ g) :
    -20*T.F*T.Z ≤ O.gap ∧ -20*T.F*T.Z ≤ O.head := by
  have ht : T.Z ≤ T.F*T.Z :=
    le_mul_of_one_le_left T.Z_pos.le (by linarith only [T.F_ge,T.B_ge])
  constructor
  · linarith only [hs,ht,O.coarse,O.head_cap E,T.Z_pos]
  · linarith only [hs,ht,O.coarse,O.gap_cap E,T.Z_pos]

end Outgoing

end
end KPZ.Matching
