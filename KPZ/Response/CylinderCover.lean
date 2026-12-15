module

public import KPZ.Response.CylinderControl

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Cylinder

open Exposure
open scoped ENNReal

open Calibration Fields Diameter
open Ramp (Prices)

variable {r : ℝ≥0} {D ρ : ℝ} {B E : Box} {x y z c : ℤ} {u v : List Move}

def margin (r : ℝ≥0) (B E : Box) :=
  ∀ x ∈ B, ∀ i : ℤ, |(i:ℝ)-x| ≤ spatialWidth r → i ∈ E

def indices (D ρ : ℝ) := window 0 ⌈D/ρ+1⌉₊

def center (r : ℝ≥0) (c : ℤ) (ρ : ℝ) (j : ℤ) := c + ⌊(j:ℝ)*(ρ*spatialWidth r)⌋

def radius (r : ℝ≥0) (ρ : ℝ) := ⌈3*(ρ*spatialWidth r)⌉₊

theorem covered (hρ : 0 < ρ) (hl : 1 ≤ ρ*spatialWidth r)
    (hx : |(x:ℝ)-c| ≤ D*spatialWidth r) :
    ∃ j ∈ indices D ρ, |(x:ℝ) - center r c ρ j| ≤ 2*(ρ*spatialWidth r) := by
  let m := ρ*spatialWidth r
  have hm : 0 < m := zero_lt_one.trans_le hl
  let z := ((x:ℝ)-c)/m
  have hz : |z| ≤ D/ρ := by
    unfold z
    rw [abs_div,abs_of_pos hm,div_le_div_iff₀ hm hρ]
    unfold m
    linarith only [mul_le_mul_of_nonneg_right hx hρ.le]
  let j := ⌊z⌋
  have hj : (j:ℝ) ≤ z := Int.floor_le z
  have hj' : z < (j:ℝ)+1 := Int.lt_floor_add_one z
  refine ⟨j,?_,?_⟩
  · rw [indices,Ramp.window_iff,Int.cast_zero,sub_zero]
    refine le_trans (abs_le.mpr ?_) (Nat.le_ceil _)
    obtain ⟨h₁,h₂⟩ := abs_le.mp hz
    constructor <;> linarith only [h₁,h₂,hj,hj']
  have h₁ := (le_div_iff₀ hm).mp hj
  have h₂ := (div_lt_iff₀ hm).mp hj'
  rw [center,Int.cast_add]
  change |(x:ℝ) - (c + (⌊(j:ℝ)*m⌋:ℝ))| ≤ 2*m
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,Int.floor_le ((j:ℝ)*m),
    Int.lt_floor_add_one ((j:ℝ)*m),show 1 ≤ m from hl]

theorem covered_pair (hρ : 10*ρ ≤ 1) (hr : 0 < r) (hl : 1 ≤ ρ*spatialWidth r)
    (hm : margin r B E) (hx : x ∈ B) (hz : |(x:ℝ)-z| ≤ 2*(ρ*spatialWidth r))
    (hxy : 11*(ρ*spatialWidth r) < |(x:ℝ)-y|)
    (hu : ∀ i, visits x u i → |(i:ℝ)-x| ≤ ρ*spatialWidth r)
    (hv : ∀ i, visits y v i → |(i:ℝ)-y| ≤ ρ*spatialWidth r)
    (hi : inside B y v) :
    window z (2*radius r ρ) ⊆ E ∧ inside (window z (radius r ρ)) x u ∧
      inside (E \ window z (2*radius r ρ)) y v := by
  have h₁ : (↑(2*radius r ρ:ℕ):ℝ) ≤ 8*(ρ*spatialWidth r) := by
    rw [Nat.cast_mul,Nat.cast_ofNat,radius]
    linarith only [hl,Nat.ceil_lt_add_one (show 0 ≤ 3*(ρ*spatialWidth r) by linarith only [hl])]
  have h₂ := mul_le_mul_of_nonneg_right hρ (spatialWidth_pos hr).le
  refine ⟨?_,inside.of_visits ?_,inside.of_visits ?_⟩
  · intro i hi
    apply hm _ hx
    rw [abs_sub_comm]
    have hh := Ramp.window_iff.mp hi
    rw [abs_sub_comm] at hh
    linarith only [abs_sub_le (x:ℝ) z i,hz,hh,h₁,h₂]
  · intro i h
    rw [Ramp.window_iff,radius]
    exact le_trans (by linarith only [abs_sub_le (i:ℝ) x z,hu _ h,hz]) (Nat.le_ceil _)
  intro i h
  refine Finset.mem_sdiff.mpr ⟨hm _ (h.mem hi) _ (by simpa using (spatialWidth_pos hr).le),fun hh => ?_⟩
  have hh' := Ramp.window_iff.mp hh
  rw [abs_sub_comm] at hh'
  linarith only [abs_sub_le (x:ℝ) z y,abs_sub_le (z:ℝ) i y,hv _ h,hz,hxy,hh',h₁]

end Cylinder

end Coordinates

end Response

end
end KPZ
