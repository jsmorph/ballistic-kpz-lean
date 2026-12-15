module

public import KPZ.Matching.Scale

@[expose] public section

namespace KPZ.Matching

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Response Response.Coordinates Response.Coordinates.Band
open Response.Coordinates.Geometry

open Response.Coordinates.Coarse

variable {N : ℝ≥0} {T : Scale} {A : World N} {y : Input} {a b c d u v g l k t D : ℝ}
    {x i j : ℤ} {w p f : List Move}

abbrev RegularOn (T : Scale) (y : Input) :=
  Geometry.Local T.S y T.r T.K T.τ T.μ

abbrev OriginalAt (T : Scale) (e : Experiment) (N : ℝ≥0) (c : Center) (y : Input) :=
  Original T.S y c N T.r T.τ T.μ T.D T.ξ T.ξ' T.w₀ e

structure Seed (T : Scale) (A : World N) where
  original : OriginalAt T A.e N A.c A.y
  localRows : RegularOn T A.y
  sound : Sound T.S A.y
  wit : ∀ i, Witness (A.J i) N A.c A.y (T.τ*T.Z) (site i)
  ref : A.ref = earned 0 A.last (wit false).back
  apart : Apart (read A.y A.first 0) (A.beginSite false (wit false).index) (wit false).front
    (A.beginSite true (wit true).index) (wit true).front

theorem seed {e : Experiment} {c : Center} (ho : OriginalAt T e N c y)
    (hl : RegularOn T y) (hs : Sound T.S y) :
    ∃ r₀, Nonempty (Seed T (N := N) ⟨c,e,y,r₀⟩) := by
  obtain ⟨p,q,h⟩ := ho.witnesses
  let A : World N := ⟨c,e,y,earned 0 ((N:ℝ)-c.2) p.back⟩
  let f : ∀ i, Witness (A.J i) N c y (T.τ*T.Z) (site i)
    | false => p
    | true => q
  exact ⟨A.ref,⟨⟨ho,hl,hs,f,rfl,h⟩⟩⟩

namespace Seed

variable (P : Seed T A) (m : Bool)

include P

theorem room : A.Room T.r :=
  ⟨by unfold World.first; linarith only [P.original.before],P.original.after⟩

theorem fits : A.first ≤ 0 ∧ 0 ≤ A.last :=
  ⟨by linarith only [P.room.left,T.real_pos],by linarith only [P.room.right,T.real_pos]⟩

theorem sampled : A.At T.S A.y := P.original.sampled

theorem maximum : Maximal (A.J m) N A.c A.y (T.τ*T.Z) := P.original.maximum (A.prize m)
theorem global : Global T.S A.y A.c N T.r T.τ T.μ (A.J m) := P.original.global (A.prize m)
theorem meeting : Meeting T.S A.y A.c N T.r T.D T.ξ T.ξ' T.w₀ (A.J m) :=
  P.original.meeting (A.prize m)

abbrev start := A.beginSite m (P.wit m).index
abbrev front := (P.wit m).front
abbrev back := (P.wit m).back
abbrev walk := P.front m ++ P.back m

def up := (A.J m).reward (P.wit m).index + earned A.first 0 (P.front m) - A.level m + A.ref
def down := earned 0 A.last (P.back m) - A.ref

theorem first : Segment (read A.y A.first 0) (P.start m) (P.front m) := (P.wit m).first
theorem last : Segment (read A.y 0 A.last) (site m) (P.back m) := (P.wit m).last
theorem finish : endpoint (P.start m) (P.front m) = site m := (P.wit m).finish

theorem entered : A.Front m A.y 0 (site m) (P.up m) :=
  ⟨_,(P.wit m).near.1,_,P.first m,P.finish m,rfl⟩

theorem leaves : A.Back A.y 0 (site m) (P.down m) := ⟨_,P.last m,rfl⟩

theorem balance : -T.τ*T.Z ≤ P.up m + P.down m := by
  have h := (P.wit m).near.2.2
  rw [total,earned_append _ 0] at h
  unfold up down front back World.first World.last World.level
  linarith only [h]

theorem origin : P.down false = 0 := by unfold down; rw [P.ref]; exact sub_self _

theorem mixed (i : Bool) : P.up m + P.down i ≤ T.τ*T.Z := by
  have ha : Allowed 0 (site m) (site i) 0 := by
    apply Allowed.vacancy
    · cases m <;> simp [site]
    · cases i <;> simp [site]
  simpa only [Nat.cast_zero,add_zero] using
    (P.entered m).option (P.leaves i) ha (P.maximum m)

theorem down_bound : |P.down m| ≤ 2*T.τ*T.Z := by
  rw [abs_le]
  constructor
  · linarith only [P.balance m,P.mixed m false,P.origin]
  · linarith only [P.balance false,P.mixed false m,P.origin]

theorem up_bound : |P.up m| ≤ 3*T.τ*T.Z := by
  rw [abs_le]
  constructor
  · linarith only [P.balance m,(abs_le.mp (P.down_bound m)).2]
  · linarith only [P.mixed m m,(abs_le.mp (P.down_bound m)).1]

omit P in
theorem site_near : NearZero T.r 1 (site m) := by
  cases m <;> simp [NearZero,site,T.wide,T.W_pos.le]

theorem near : Near (A.J m) N A.c A.y T.Z (P.wit m).index (P.walk m) :=
  ⟨(P.wit m).near.1,(P.wit m).near.2.1,(P.wit m).near.2.2.trans
    (add_le_add le_rfl (mul_le_of_le_one_left T.Z_pos.le T.τ_one))⟩

theorem visit : Visits T.S A.y A.c T.r (P.start m) (P.walk m) :=
  ⟨0,T.zero,by rw [abs_zero]; positivity,_,⟨_,_,rfl,P.first m,P.finish m⟩,site_near m⟩

theorem bounded {f : List Move} {x : ℤ} (ha : a ∈ T.S) (hb : b ∈ T.S)
    (hu : -8*(T.r:ℝ) ≤ a) (hab : a ≤ b) (hv : b ≤ 8*(T.r:ℝ))
    (hf : Part A.y A.first a b A.last (P.start m) (P.walk m) x f) :
    Boxed T.r T.M x f ∧ |earned a b f| ≤ T.M*T.Z := by
  have he := (P.global m).cost (P.near m) (P.visit m) ha hb hu hab hv hf
  obtain ⟨j,g,hg,hr⟩ := (P.global m).range (P.near m) (P.visit m)
  exact ⟨boxed_part (part_sub P.sampled.toSound (horizons_start _ _ _)
    (horizons_stop _ _ _) (horizons_subset _ _ _ T.m8) (horizons_subset _ _ _ T.p8)
    (horizons_subset _ _ _ ha) (horizons_subset _ _ _ hb) P.room.left hu hab hv
    P.room.right hg hf) hr,he⟩

end Seed

end
end KPZ.Matching
