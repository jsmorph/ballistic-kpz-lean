module

public import KPZ.Matching.Connection

@[expose] public section

namespace KPZ.Matching

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Response Response.Coordinates Response.Coordinates.Band
open Response.Coordinates.Geometry

open ShortRows

variable {N : ℝ≥0} {T : Scale} {A B : World N} {P : Seed T A} {Q : Seed T B}
    {s : Row → ℝ} {y z : Input} {a b R g : ℝ} {i j x : ℤ} {m : Bool}

structure Anchor (T : Scale) (R a : ℝ) (x : ℤ) : Prop where
  small : T.B ≤ R
  large : R ≤ T.K
  cut : a ∈ T.S
  low : -2*(T.r:ℝ) ≤ a
  high : a ≤ 2*(T.r:ℝ)
  site : NearZero T.r R x

theorem Anchor.one (h : Anchor T R a x) : 1 ≤ R := T.B_ge.trans h.small

theorem Anchor.wide (h : Anchor T R a x) : Anchor T T.K a x :=
  ⟨T.B_K,le_rfl,h.cut,h.low,h.high,h.site.mono T.pos h.large⟩

theorem Anchor.cost (h : Anchor T R a x) : T.B ≤ T.μ.C R :=
  h.small.trans ((le_add_of_nonneg_right zero_le_one).trans (T.μ.large h.one))

structure Standing (P : Seed T A) (y : Input) : Prop where
  law : A.At T.S y
  localRows : RegularOn T y
  left : read y A.first (-3*T.r) = read A.y A.first (-3*T.r)
  right : read y (3*T.r) A.last = read A.y (3*T.r) A.last

theorem Seed.standing (P : Seed T A) : Standing P A.y := ⟨P.sampled,P.localRows,rfl,rfl⟩

theorem Change.standing (E : Change P Q s y z) : Standing P y :=
  ⟨E.old,E.localRows,E.outside (.inl (by linarith only [T.real_pos])),
    E.outside (.inr (by linarith only [T.real_pos]))⟩

namespace Standing

variable (E : Standing P y)
include E

theorem front (m : Bool) (h : Anchor T R a x) :
    ∃ g, A.Front m y a x g ∧ -2*T.μ.C R*T.Z ≤ g := by
  let I := P.inlet m T.m3 le_rfl (by linarith only [T.real_pos])
  have hi := I.site_bound.mono T.pos (T.M_B.trans h.small)
  obtain ⟨_,hf,hf'⟩ := bounded_of_connect (E.localRows.join h.one h.large
    ⟨T.m3,h.cut,by linarith only [T.real_pos],by linarith only [T.real_pos,h.low],
      by linarith only [T.real_pos,h.high]⟩
    (by linarith only [T.real_pos,h.low]) hi h.site)
  refine ⟨_,(I.front.read_eq E.left.symm).extend hf.leg E.law T.m3 h.cut
    (by linarith only [P.room.left,T.real_pos]) (by linarith only [T.real_pos,h.low]),?_⟩
  have hh : T.M+3*T.τ ≤ T.μ.C R := by
    apply le_trans _ h.cost
    unfold Scale.B
    linarith only [T.M_le,T.τ_one]
  linarith only [hf',(abs_le.mp (P.up_bound m)).1,(abs_le.mp I.bounded.2).2,
    mul_le_mul_of_nonneg_right hh T.Z_pos.le]

theorem back (h : Anchor T R a x) :
    ∃ g, A.Back y a x g ∧ -2*T.μ.C R*T.Z ≤ g := by
  let I := P.outlet T.p3 (by linarith only [T.real_pos]) le_rfl
  have hi := I.site_bound.mono T.pos (T.M_B.trans h.small)
  obtain ⟨_,hf,hf'⟩ := bounded_of_connect (E.localRows.join h.one h.large
    ⟨h.cut,T.p3,by linarith only [T.real_pos,h.low],by linarith only [T.real_pos,h.high],
      by linarith only [T.real_pos]⟩
    (by linarith only [T.real_pos,h.high]) h.site hi)
  refine ⟨_,(I.back.read_eq E.right.symm).extend hf.leg E.law h.cut T.p3
    (by linarith only [T.real_pos,h.high]) (by linarith only [T.real_pos,P.room.right]),?_⟩
  linarith only [hf',(abs_le.mp I.bounded.2).2,
    mul_le_mul_of_nonneg_right (T.M_B.trans h.cost) T.Z_pos.le]

end Standing

theorem Seed.front_cap (P : Seed T A) (h : Anchor T R a x) (hp : A.Front m A.y a x g) :
    g ≤ 2*T.μ.C R*T.Z := by
  obtain ⟨_,hf,hf'⟩ := P.standing.back h
  have hu := hp.bound hf P.sampled h.cut (by linarith only [P.room.left,T.real_pos,h.low])
    (by linarith only [P.room.right,T.real_pos,h.high]) (P.maximum m)
  linarith only [hu,hf']

theorem Seed.back_cap (P : Seed T A) (h : Anchor T R a x) (hp : A.Back A.y a x g) :
    g ≤ 2*T.μ.C R*T.Z := by
  obtain ⟨_,hf,hf'⟩ := P.standing.front false h
  have hu := hf.bound hp P.sampled h.cut (by linarith only [P.room.left,T.real_pos,h.low])
    (by linarith only [P.room.right,T.real_pos,h.high]) (P.maximum false)
  linarith only [hu,hf']

end
end KPZ.Matching
