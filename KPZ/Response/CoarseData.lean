module

public import KPZ.Response.BandValue

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Coarse

open Band

/-- The functions give rewards on their permitted sets.
The maximum is centered by the duration of the experiment. -/
structure Problem (N : ℝ) where
  starts : Set ℤ
  site : ℤ → ℤ
  launch : ℤ → ℝ
  stops : Set ℤ
  prize : ℤ → ℝ
  maximum : Input → ℝ
  measurable : Measurable maximum

variable {N : ℝ}

namespace Problem

def front (J : Problem N) (a : ℝ) (i : ℤ) (p : List Move) :=
  J.launch i + earned 0 a p

def back (J : Problem N) (a : ℝ) (x : ℤ) (p : List Move) :=
  earned a N p + J.prize (endpoint x p)

def total (J : Problem N) (i : ℤ) (p : List Move) :=
  J.launch i + earned 0 N p + J.prize (endpoint (J.site i) p)

def Admits (J : Problem N) (y : Input) (i : ℤ) (p : List Move) :=
  i ∈ J.starts ∧ Segment (read y 0 N) (J.site i) p ∧ endpoint (J.site i) p ∈ J.stops

structure Valid (J : Problem N) (y : Input) : Prop where
  bound : ∀ i p, J.Admits y i p → J.total i p ≤ J.maximum y
  attained : ∃ i p, J.Admits y i p ∧ J.maximum y = J.total i p

def Near (J : Problem N) (y : Input) (K : ℝ) (i : ℤ) (p : List Move) :=
  J.Admits y i p ∧ J.maximum y ≤ J.total i p + K

theorem total_split (J : Problem N) (a : ℝ) (i : ℤ) (p q : List Move) :
    J.total i (p++q) = J.front a i p + J.back a (endpoint (J.site i) p) q := by
  rw [total,front,back,earned_append 0 a N,endpoint_append]
  ring

theorem front_add (J : Problem N) (a b : ℝ) (i : ℤ) (p q : List Move) :
    J.front b i (p++q) = J.front a i p + earned a b q := by
  rw [front,front,earned_append 0 a b,add_assoc]

theorem back_add (J : Problem N) (a b : ℝ) (x : ℤ) (p q : List Move) :
    J.back a x (p++q) = earned a b p + J.back b (endpoint x p) q := by
  rw [back,back,earned_append a b N,endpoint_append,add_assoc]

end Problem

structure Frame where
  t : ℝ≥0
  c : ℤ
  u : ℝ
  v : ℝ
  D : Box

namespace Frame

def low (F : Frame) := F.u-2*F.t
def top (F : Frame) := F.u+4*F.t
def B (F : Frame) := outer F.t F.c
def A (F : Frame) := core F.t F.c

structure Ready (F : Frame) (S : Set ℝ) (N : ℝ) : Prop where
  large : 1 ≤ Band.radius F.t
  fits : F.B ⊆ F.D
  lo : 0 ≤ F.low
  hi : F.top ≤ N
  order : F.u ≤ F.v
  width : F.v ≤ F.u + F.t
  initial : 0 ∈ S
  terminal : N ∈ S
  start : F.low ∈ S
  finish : F.top ∈ S
  first : F.u ∈ S
  last : F.v ∈ S
  grid : Band.grid F.u F.v ⊆ S

variable {F : Frame} {S : Set ℝ}

theorem before (F : Frame) : F.low ≤ F.u :=
  sub_le_self _ (by positivity)

theorem Ready.after (h : F.Ready S N) : F.v ≤ F.top :=
  h.width.trans (add_le_add le_rfl (le_mul_of_one_le_left F.t.coe_nonneg (by norm_num)))

theorem Ready.subset (h : F.Ready S N) : F.A ⊆ F.B := core_outer h.large _

end Frame

structure Ends where
  i : ℤ
  p : List Move
  z : ℤ
  q : List Move

open scoped Exposure

instance : Countable Ends :=
  Function.Injective.countable (f := fun e : Ends => (e.i,e.p,e.z,e.q)) <| by
    rintro ⟨i,p,z,q⟩ ⟨j,r,x,s⟩
    simp

def Ends.tip (e : Ends) (J : Problem N) := endpoint (J.site e.i) e.p

def Ends.base (e : Ends) (J : Problem N) (F : Frame) :=
  J.front F.low e.i e.p + J.back F.top e.z e.q

def Connects (y : Input) (K : ℝ) (D : Box) (a b : ℝ) (x z : ℤ) :=
  ∃ w, Segment (read y a b) x w ∧ endpoint x w = z ∧ inside D x w ∧ -K ≤ earned a b w

def Links (F : Frame) (S : Set ℝ) (y : Input) (K : ℝ) (x z : ℤ) :=
  ∀ a ∈ S, F.u ≤ a → a ≤ F.v → ∀ i ∈ F.B,
    Connects y K F.D F.low a x i ∧ Connects y K F.D a F.top i z

structure Witness (F : Frame) (S : Set ℝ) (y : Input) (K : ℝ)
    (J : Problem N) (e : Ends) : Prop where
  start : e.i ∈ J.starts
  front : Segment (read y 0 F.low) (J.site e.i) e.p
  back : Segment (read y F.top N) e.z e.q
  finish : endpoint e.z e.q ∈ J.stops
  budget : J.maximum y ≤ e.base J F + 2*K
  links : Links F S y K (e.tip J) e.z

def Event (F : Frame) (S : Set ℝ) (K : ℝ) (J P : Problem N) : Set Input :=
  {y | ∃ e f, Witness F S y K J e ∧ Witness F S y K P f ∧
    Apart (read y 0 F.low) (J.site e.i) e.p (P.site f.i) f.p}

def Survives (a K : ℝ) (J P : Problem N) (y : Input) :=
  ∃ i p q j r s,
    Segment (read y 0 a) (J.site i) p ∧ Segment (read y 0 a) (P.site j) r ∧
    J.Near y K i (p++q) ∧ P.Near y K j (r++s) ∧
    Apart (read y 0 a) (J.site i) p (P.site j) r

end Coarse

end Coordinates

end Response

end
end KPZ
