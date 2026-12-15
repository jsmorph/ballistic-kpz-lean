module

public import KPZ.NestTransport.Portions
public import KPZ.NestTransport.Discovery
public import KPZ.Response.CylinderScale

@[expose] public section

namespace KPZ

namespace Response

open Intervals

namespace Coordinates

namespace Nest

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields Geometry Shell

variable {c : Center} {N r : ℝ≥0} {T S : Set ℝ} {x : Input} {a b : ℝ}
  {i j : ℤ} {v w : List Move} {J : Prizes} {L D K τ ξ : ℝ} {μ : Modulus}
open Band (earned earned_append)
namespace Discovery

variable {k : ℤ} {p f : List Move} {ε : ℝ}

def allowance (μ : Modulus) (D : ℝ) := 3*μ.C D + 1

theorem allowance_ge (μ : Modulus) (hD : 1 ≤ D) : D ≤ allowance μ D := by
  unfold allowance
  linarith only [μ.large hD,hD]

structure Scope (μ : Modulus) (D K τ ξ : ℝ) (N r : ℝ≥0) (c : Center) (T : Set ℝ)
    (x : Input) : Prop where
  clear : Clear μ K τ c N r T x
  one : 1 ≤ D
  limit : allowance μ D ≤ K
  slack : ξ ≤ 1
  pos : 0 < r
  before : -c.2 ≤ -8*r
  after : 8*(r:ℝ) ≤ N-c.2
  left : -8*(r:ℝ) ∈ relative c T
  right : 8*(r:ℝ) ∈ relative c T
  initial : 0 ∈ T
  center : c.2 ∈ T
  terminal : (N:ℝ) ∈ T

theorem size (hr : 0 < r) :
    spatialWidth (8*r) ≤ 8*spatialWidth r ∧ beta (8*r) ≤ 8*beta r := by
  have he : (1/8:ℝ≥0)*(8*r) = r := by
    rw [← mul_assoc,show (1/8:ℝ≥0)*8 = 1 by norm_num,one_mul]
  obtain ⟨h₁,_,h₂,_⟩ := Cylinder.scale (show 0 < 8*r by positivity)
    (show (0:ℝ≥0)<1/8 by norm_num) (by exact_mod_cast (show (1:ℝ)/8 ≤ 1 by norm_num))
  rw [he] at h₁ h₂
  norm_num at h₁ h₂
  constructor <;> linarith only [h₁,h₂]

theorem expand (hr : 0 < r) (hD : 1 ≤ D) (hx : NearZero r D i) : NearZero (8*r) D i :=
  hx.trans (mul_le_mul_of_nonneg_left
    (spatialWidth_mono hr (le_mul_of_one_le_left r.coe_nonneg (by norm_num))) (zero_le_one.trans hD))

namespace Scope

variable (h : Scope μ D K τ ξ N r c T x)
include h

theorem allowed : D ≤ K := (allowance_ge μ h.one).trans h.limit

theorem start : 0 ≤ c.2 := by linarith only [h.before,r.coe_nonneg]

theorem stop : c.2 ≤ N := by linarith only [h.after,r.coe_nonneg]

theorem near :
    (Annulus.objective J N).Near x (ξ*beta r) i w ↔
      Geometry.Near J N c (recenter c x) (ξ*beta r) i w :=
  h.clear.near h.initial h.center h.terminal h.start h.stop

theorem span (ha : a ∈ relative c T) (hb : b ∈ relative c T) (hl : -8*(r:ℝ) ≤ a)
    (hab : a ≤ b) (hu : b ≤ 8*(r:ℝ)) : Geometry.Span (relative c T) (8*r) a b :=
  ⟨ha,hb,by push_cast; linarith only [hl,NNReal.coe_pos.mpr h.pos],hab,by push_cast; linarith only [hu,NNReal.coe_pos.mpr h.pos]⟩

end Scope

theorem physical {z : Tile} (hz : |(z.2:ℝ)-c.1| ≤ spatialWidth r) (hp : Boxed r D j p) :
    inside (testBand (D+1) r z) (j+c.1) p := by
  apply inside.of_visits
  rintro i ⟨f,g,rfl,rfl⟩
  have h₁ : |(endpoint j f:ℝ)| ≤ D*spatialWidth r := hp ⟨f,g,rfl,rfl⟩
  rw [endpoint_shift,testBand,Ramp.window_iff,Int.cast_add]
  apply le_trans _ (Nat.le_ceil _)
  rw [abs_le]
  obtain ⟨h₂,h₃⟩ := abs_le.mp hz
  obtain ⟨h₄,h₅⟩ := abs_le.mp h₁
  constructor <;> linarith only [h₂,h₃,h₄,h₅]

end Discovery

end
end Nest

end Coordinates

end Response

end KPZ
