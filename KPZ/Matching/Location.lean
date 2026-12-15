module

public import KPZ.Matching.Rates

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

def penalty (T : Scale) (m n : Bool) := if m = n then 0 else T.ξ

theorem penalty_nonneg (T : Scale) (m n : Bool) : 0 ≤ penalty T m n := by
  unfold penalty
  split
  · exact le_rfl
  · exact T.ξ_pos.le.trans T.ξ_le

theorem penalty_eq (h : penalty T m n < T.ξ) : m = n := by
  by_contra hn
  rw [penalty,ite_eq_right hn] at h
  exact lt_irrefl _ h

theorem Scale.Fine.near (h : T.Fine) : T.e ≤ T.μ.δ T.Q T.t :=
  by linarith only [T.fine,T.s_pos,h.move]

theorem Incoming.locate (I : Incoming P Q s y m x g) (E : Change P Q s y z)
    (hl : -20*T.F*T.Z ≤ I.gap) :
    ∃ n : Bool, -(T.r:ℝ)/2-I.inner.v ≤ T.e*T.r ∧
      |(I.inner.z:ℝ)-(Q.exit n).pos| ≤ T.e*T.W ∧
      g+penalty T m n*T.Z+(Q.exit n).gain ≤ (leftGain s+6*T.t)*T.Z+I.tail := by
  obtain ⟨k,h₁,h₂,h₃,h₄,h₅⟩ := I.outer.locate I.outer_high
  obtain ⟨n,h₆,h₇,h₈,h₉,h₁₀⟩ := I.inner.locate I.inner_high
  have gap := gap_motion E I.outer.right I.inner.left (I.outer.stop.trans I.inner.start)
    (by linarith only [h₂,h₆]) I.short hl
  have he : k = n := Scale.gap_eq (T := T) (i := I.outer.z) (j := I.inner.x) h₄ h₈ gap.2
  subst k
  refine ⟨n,h₇,h₉,?_⟩
  have ht : |I.outer.u-(-2*(T.r:ℝ))| ≤ T.μ.δ T.Q T.t*T.r := by
    rw [abs_of_nonneg (sub_nonneg.mpr I.outer.start)]
    exact h₁.trans (mul_le_mul_of_nonneg_right E.fine.near T.real_pos.le)
  have hx : |(I.outer.x:ℝ)-(P.entry n).pos| ≤ T.μ.δ T.Q T.t*T.W :=
    h₃.trans (mul_le_mul_of_nonneg_right E.fine.near T.W_pos.le)
  have hu := (P.entry n).compare (by linarith only [T.real_pos]) T.τ_t T.t_z
    I.outer.left.cut (by linarith only [I.outer.start,T.real_pos])
    (by linarith only [I.outer.order,I.outer.stop,T.real_pos]) (I.outer.left.site.mono T.pos T.B_Q)
    ht hx I.front
  have hp : I.start+(P.entry n).gain+penalty T m n*T.Z ≤ 3*T.t*T.Z := by
    unfold penalty
    split
    · simpa using hu.1
    · rename_i hn
      have hh : I.start+(P.entry n).gain < (3*T.t-T.ξ)*T.Z :=
        lt_of_not_ge fun h => hn (hu.2 h)
      linarith only [hh]
  change _ ≤ (_-(-(P.entry n).gain/T.Z)+_)*T.Z at h₅
  change _ ≤ (_-(Q.exit n).gain/T.Z+_)*T.Z at h₁₀
  rw [add_mul,sub_mul,div_mul_cancel₀ _ T.Z_pos.ne'] at h₅ h₁₀
  unfold leftGain
  linarith only [I.total,h₅,h₁₀,hp,gap.1,mul_le_mul_of_nonneg_right T.short T.Z_pos.le,
    mul_le_mul_of_nonneg_right T.fine T.Z_pos.le]

theorem Outgoing.locate (O : Outgoing P Q s y x g) (E : Change P Q s y z)
    (hl : -20*T.F*T.Z ≤ O.gap) :
    O.inner.u-(T.r:ℝ)/2 ≤ T.e*T.r ∧ |(O.inner.x:ℝ)-Q.lower.pos| ≤ T.e*T.W ∧
      g+Q.lower.gain ≤ (rightGain s+7*T.t)*T.Z+O.head := by
  obtain ⟨_,h₁,h₂,h₃,h₄,h₅⟩ := O.outer.locate O.outer_high
  obtain ⟨_,h₆,h₇,h₈,h₉,h₁₀⟩ := O.inner.locate O.inner_high
  have gap := gap_motion E O.inner.right O.outer.left (O.inner.stop.trans O.outer.start)
    (by linarith only [h₇,h₁]) O.short hl
  refine ⟨h₆,h₈,?_⟩
  have ht : |O.outer.v-2*(T.r:ℝ)| ≤ T.μ.δ T.Q T.t*T.r := by
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr O.outer.stop)]
    exact h₂.trans (mul_le_mul_of_nonneg_right E.fine.near T.real_pos.le)
  have hx : |(O.outer.z:ℝ)-P.upper.pos| ≤ T.μ.δ T.Q T.t*T.W :=
    h₄.trans (mul_le_mul_of_nonneg_right E.fine.near T.W_pos.le)
  have hp := P.upper.compare O.outer.right.cut
    (by linarith only [T.real_pos,O.outer.start,O.outer.order])
    (by linarith only [O.outer.stop,T.real_pos]) (O.outer.right.site.mono T.pos T.B_Q)
    ht hx O.back
  change _ ≤ (_-(-P.upper.gain/T.Z)+_)*T.Z at h₅
  change _ ≤ (_-Q.lower.gain/T.Z+_)*T.Z at h₁₀
  rw [add_mul,sub_mul,div_mul_cancel₀ _ T.Z_pos.ne'] at h₅ h₁₀
  unfold rightGain
  linarith only [O.total,h₅,h₁₀,hp,gap.1,mul_le_mul_of_nonneg_right T.short T.Z_pos.le,
    mul_le_mul_of_nonneg_right T.fine T.Z_pos.le]

end
end KPZ.Matching
