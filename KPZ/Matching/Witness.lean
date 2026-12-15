module

public import KPZ.Matching.Seed

@[expose] public section

namespace KPZ.Matching

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Response Response.Coordinates Response.Coordinates.Band
open Response.Coordinates.Geometry

open Response.Coordinates.Coarse

variable {N : ℝ≥0} {T : Scale} {A : World N} {m : Bool} {a b : ℝ}
    {P : Seed T A}

structure Inlet (P : Seed T A) (m : Bool) (a : ℝ) where
  left : a ∈ T.S
  low : -3*(T.r:ℝ) ≤ a
  high : a ≤ -(T.r:ℝ)/4
  before : List Move
  after : List Move
  split : P.front m = before++after
  first : Segment (read A.y A.first a) (P.start m) before
  last : Segment (read A.y a 0) (endpoint (P.start m) before) after

structure Outlet (P : Seed T A) (a : ℝ) where
  right : a ∈ T.S
  low : (T.r:ℝ)/2 ≤ a
  high : a ≤ 3*(T.r:ℝ)
  before : List Move
  after : List Move
  split : P.back false = before++after
  first : Segment (read A.y 0 a) 0 before
  last : Segment (read A.y a A.last) (endpoint 0 before) after

namespace Seed

def inlet (P : Seed T A) (m : Bool) (ha : a ∈ T.S)
    (hl : -3*(T.r:ℝ) ≤ a) (hr : a ≤ -(T.r:ℝ)/4) : Inlet P m a :=
  Classical.choice <| by
    obtain ⟨p,f,he,hp,hf⟩ := P.sampled.split (horizons_start _ _ _)
      (horizons_subset _ _ _ T.zero) (horizons_subset _ _ _ ha)
      (by linarith only [P.room.left,T.real_pos,hl] : A.first ≤ a)
      (by linarith only [T.real_pos,hr]) (P.first m)
    exact ⟨⟨ha,hl,hr,p,f,he,hp,hf⟩⟩

def outlet (P : Seed T A) (ha : a ∈ T.S)
    (hl : (T.r:ℝ)/2 ≤ a) (hr : a ≤ 3*(T.r:ℝ)) : Outlet P a :=
  Classical.choice <| by
    obtain ⟨p,f,he,hp,hf⟩ := P.sampled.split (horizons_subset _ _ _ T.zero)
      (horizons_stop _ _ _) (horizons_subset _ _ _ ha)
      (by linarith only [T.real_pos,hl]) (by linarith only [P.room.right,T.real_pos,hr] : a ≤ A.last)
      (P.last false)
    exact ⟨⟨ha,hl,hr,p,f,he,hp,hf⟩⟩

end Seed

namespace Inlet

variable (I : Inlet P m a)

def pos := endpoint (P.start m) I.before

def gain := earned a 0 I.after

theorem finish : endpoint I.pos I.after = site m := by
  rw [pos,← endpoint_append,← I.split,P.finish]

theorem leg : Leg A.y a 0 I.pos (site m) I.gain :=
  ⟨I.after,I.last,I.finish,rfl⟩

theorem part : Part A.y A.first a 0 A.last (P.start m) (P.walk m) I.pos I.after := by
  refine ⟨I.before,P.back m,by rw [Seed.walk,I.split],I.first,rfl,I.last,?_⟩
  rw [I.finish]
  exact P.last m

theorem bounded : Boxed T.r T.M I.pos I.after ∧ |I.gain| ≤ T.M*T.Z :=
  P.bounded m I.left T.zero (by linarith only [I.low,T.real_pos])
    (by linarith only [I.high,T.real_pos]) (by linarith only [T.real_pos]) I.part

theorem site_bound : NearZero T.r T.M I.pos := I.bounded.1.start

theorem safe : A.SafeFront m T.r T.D a I.pos (P.up m-I.gain) := by
  obtain ⟨p,f,he,hp,hf⟩ := P.sampled.split (horizons_start _ _ _) (horizons_subset _ _ _ I.left)
    (horizons_subset _ _ _ T.m8) P.room.left
    (by linarith only [I.low,T.real_pos]) I.first
  have h : Part A.y A.first (-8*T.r) a A.last (P.start m) (P.walk m) (endpoint (P.start m) p) f :=
    ⟨p,I.after++P.back m,by rw [Seed.walk,I.split,he,List.append_assoc],hp,rfl,hf,by
      rw [← endpoint_append,← he]
      exact P.sampled.concat (horizons_subset _ _ _ I.left) (horizons_subset _ _ _ T.zero)
        (horizons_stop _ _ _) (by linarith only [I.high,T.real_pos]) P.fits.2 I.last
        (by rw [show endpoint (endpoint (P.start m) I.before) I.after = _ from I.finish]
            exact P.last m)⟩
  have hb := (P.bounded m T.m8 I.left le_rfl (by linarith only [I.low,T.real_pos])
    (by linarith only [I.high,T.real_pos]) h).1
  refine ⟨_,_,_,⟨_,(P.wit m).near.1,p,hp,rfl,rfl⟩,
    ⟨f,hf,by rw [pos,he,endpoint_append],rfl,hb.mono T.pos T.M_D⟩,?_⟩
  rw [Seed.up,gain,I.split,he,earned_append _ a,earned_append _ (-8*(T.r:ℝ))]
  ring

theorem front : A.Front m A.y a I.pos (P.up m-I.gain) :=
  I.safe.front P.sampled P.room T.m8 I.left (by linarith only [I.low,T.real_pos])

theorem apart (I : Inlet P false a) (J : Inlet P true a) :
    Apart (read A.y a 0) I.pos I.after J.pos J.after := by
  have h : Apart (read A.y A.first 0) (P.start false) (P.front false)
      (P.start true) (P.front true) := P.apart
  rw [I.split,J.split] at h
  exact h.right P.sampled.toSound (horizons_start _ _ _) (horizons_subset _ _ _ I.left)
    (horizons_subset _ _ _ T.zero) (by linarith only [P.room.left,I.low,T.real_pos] : A.first ≤ a)
    (by linarith only [I.high,T.real_pos]) I.first J.first

theorem order (I : Inlet P false a) (J : Inlet P true a) : I.pos < J.pos :=
  ordered I.last J.last (I.apart J)
    (by rw [I.finish,J.finish]; exact zero_lt_one)

end Inlet

namespace Outlet

variable (I : Outlet P a)

def pos := endpoint 0 I.before

def gain := earned 0 a I.before

theorem leg : Leg A.y 0 a 0 I.pos I.gain :=
  ⟨I.before,I.first,rfl,rfl⟩

theorem part : Part A.y A.first 0 a A.last (P.start false) (P.walk false) 0 I.before :=
  ⟨P.front false,I.after,by rw [Seed.walk,I.split,List.append_assoc],P.first false,
    P.finish false,I.first,I.last⟩

theorem bounded : Boxed T.r T.M 0 I.before ∧ |I.gain| ≤ T.M*T.Z :=
  P.bounded false T.zero I.right (by linarith only [T.real_pos])
    (by linarith only [I.low,T.real_pos]) (by linarith only [I.high,T.real_pos]) I.part

theorem site_bound : NearZero T.r T.M I.pos := I.bounded.1.finish

theorem safe : A.SafeBack T.r T.D a I.pos (-I.gain) := by
  obtain ⟨f,q,he,hf,hq⟩ := P.sampled.split (horizons_subset _ _ _ I.right) (horizons_stop _ _ _)
    (horizons_subset _ _ _ T.p8) (by linarith only [I.high,T.real_pos]) P.room.right I.last
  have hf' : Segment (read A.y 0 a) (endpoint (P.start false) (P.front false)) I.before := by
    rw [P.finish]
    exact I.first
  have h : Part A.y A.first a (8*T.r) A.last (P.start false) (P.walk false) I.pos f :=
    ⟨P.front false++I.before,q,by simp [Seed.walk,I.split,he],
      P.sampled.concat (horizons_start _ _ _) (horizons_subset _ _ _ T.zero)
        (horizons_subset _ _ _ I.right) P.fits.1 (by linarith only [I.low,T.real_pos]) (P.first _) hf',
      by rw [endpoint_append,P.finish]; rfl,hf,hq⟩
  have hb := (P.bounded false I.right T.p8 (by linarith only [I.low,T.real_pos])
    (by linarith only [I.high,T.real_pos]) le_rfl h).1
  refine ⟨_,_,_,⟨f,hf,rfl,rfl,hb.mono T.pos T.M_D⟩,⟨q,hq,rfl⟩,?_⟩
  rw [P.ref,show (P.wit false).back = _ from I.split,he,
    earned_append _ a,earned_append _ (8*(T.r:ℝ)),gain]
  ring

theorem back : A.Back A.y a I.pos (-I.gain) :=
  I.safe.back P.sampled P.room T.p8 I.right (by linarith only [I.high,T.real_pos])

end Outlet

end
end KPZ.Matching
