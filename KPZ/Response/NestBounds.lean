module

public import KPZ.NestGrid.Frames
public import KPZ.NestReplace.Basic
public import KPZ.NestTransport.Basic
public import KPZ.Response.CylinderScale

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Nest

open Coarse
open scoped ENNReal Classical

open Geometry Calibration

def coreRadius (μ : Modulus) := μ.C 1 + 5

structure Bounds (μ : Modulus) where
  Q : ℝ
  K : ℝ
  H : ℝ
  C : ℝ
  width : 100 ≤ Q
  margin : 8*μ.C (coreRadius μ)+1 ≤ Q
  large : Q+3 ≤ K
  core : coreRadius μ ≤ K
  witness : 8*μ.C 1 + 1 ≤ H
  links : 8*μ.C (coreRadius μ) ≤ H
  price : 8*μ.C K ≤ H
  test : 10*H ≤ C

theorem bounds (μ : Modulus) (B K₀ : ℝ) :
    ∃ d : Bounds μ, B+4 ≤ d.Q ∧ K₀ ≤ d.K := by
  let Q := max 100 (max (8*μ.C (coreRadius μ)+1) (B+4))
  let K := max (Q+3) (max (coreRadius μ) K₀)
  let H := max (8*μ.C 1 + 1) (max (8*μ.C (coreRadius μ)) (8*μ.C K))
  refine ⟨⟨Q,K,H,10*H,le_max_left _ _,(le_max_left _ _).trans (le_max_right _ _),
    le_max_left _ _,(le_max_left _ _).trans (le_max_right _ _),le_max_left _ _,
    (le_max_left _ _).trans (le_max_right _ _),(le_max_right _ _).trans (le_max_right _ _),
    le_rfl⟩,(le_max_right _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩

structure Nearby (Q : ℝ) (c : Center) (z : Tile) (N r : ℝ≥0) (T : Set ℝ) : Prop where
  pos : 0 < r
  integer : ∃ k : ℤ, (r:ℝ) = k
  width : 1 ≤ spatialWidth r
  before : 64*(r:ℝ) ≤ c.2
  after : 64*(r:ℝ) ≤ N-c.2
  center : c.2 ∈ T
  whole : ∀ k : ℤ, (k:ℝ) ∈ T
  time : |(z.1:ℝ)-c.2| ≤ r/8
  space : |(z.2:ℝ)-c.1| ≤ spatialWidth r
  ready : (frame Q r z).Ready T N

variable {μ : Modulus} {c : Center} {z : Tile} {N r : ℝ≥0} {T : Set ℝ}
    {x : Input} {a b : ℝ} {Q K τ : ℝ}

theorem core_ge (μ : Modulus) : 1 ≤ coreRadius μ := by
  unfold coreRadius
  linarith only [μ.large le_rfl]

theorem Bounds.cost (d : Bounds μ) : 1 ≤ d.H := by
  linarith only [d.witness,μ.large le_rfl]

theorem Bounds.probe (d : Bounds μ) : 1 ≤ d.C := by linarith only [d.cost,d.test]

theorem up_eight (hr : 0 < r) :
    spatialWidth (8*r) ≤ 8*spatialWidth r ∧ beta (8*r) ≤ 8*beta r := by
  have h := Cylinder.scale (r := 8*r) (u := (8:ℝ≥0)⁻¹)
    (by positivity) (by positivity) (inv_le_one_of_one_le₀ (by norm_num))
  rw [← mul_assoc,inv_mul_cancel₀ (by norm_num),one_mul] at h
  norm_num at h
  constructor <;> linarith only [h.1,h.2.2.1]

theorem up_mono (r : ℝ≥0) : r ≤ 8*r :=
  le_mul_of_one_le_left r.coe_nonneg (by norm_num)

def left (r : ℝ≥0) (z : Tile) := z.1-6*(r:ℝ)
def right (r : ℝ≥0) (z : Tile) := z.1+6*(r:ℝ)

theorem Nearby.int_left (h : Nearby Q c z N r T) : ∃ k : ℤ, left r z = k := by
  obtain ⟨k,hk⟩ := h.integer
  exact ⟨z.1-6*k,by simp [left,hk]⟩

theorem Nearby.int_right (h : Nearby Q c z N r T) : ∃ k : ℤ, right r z = k := by
  obtain ⟨k,hk⟩ := h.integer
  exact ⟨z.1+6*k,by simp [right,hk]⟩

theorem Nearby.span (h : Nearby Q c z N r T) (ha : a ∈ T) (hb : b ∈ T)
    (hl : (frame Q r z).low ≤ a) (hab : a ≤ b) (ht : b ≤ (frame Q r z).top) :
    Span (relative c T) (8*r) (a-c.2) (b-c.2) := by
  rw [frame_low] at hl
  rw [frame_top] at ht
  refine ⟨offset_mem _ ha,offset_mem _ hb,?_,sub_le_sub_right hab _,?_⟩ <;>
    norm_num <;> linarith only [hl,ht,(abs_le.mp h.time).1,(abs_le.mp h.time).2,r.coe_nonneg]

theorem Nearby.start (h : Nearby Q c z N r T) : 0 ≤ c.2 :=
  le_trans (by positivity) h.before

theorem Nearby.stop (h : Nearby Q c z N r T) : c.2 ≤ N :=
  sub_nonneg.mp (le_trans (by positivity) h.after)

theorem Nearby.low (h : Nearby Q c z N r T) : (frame Q r z).low ≤ c.2 := by
  rw [frame_low]
  linarith only [(abs_le.mp h.time).2,r.coe_nonneg]

theorem Nearby.top (h : Nearby Q c z N r T) : c.2 ≤ (frame Q r z).top := by
  rw [frame_top]
  linarith only [(abs_le.mp h.time).1,r.coe_nonneg]

end Nest

end Coordinates

end Response

end
end KPZ
