module

public import KPZ.Profiles.Coordinates

@[expose] public section

namespace KPZ.Profiles

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Equilibrium Fields Intervals Response
variable {ρ : ProbabilityMeasure Profile} {s t : ℝ≥0} {m n k : ℕ}
  {x y j : ℤ} {a b c₀ C A D R L p q η ε δ u v : ℝ}

open Interpolation Set
open KPZDirectedLandscape KPZDirectedLandscape.FieldProbability
variable {α d h l r u₁ u₂ : ℝ} {i : ℤ} {p₀ : ℝ≥0∞} {κ : ℕ → ℕ} {ν : FieldLaw}

open scoped Intrinsic
variable {σ : LineLaw} {A₀ W₀ : Curve} {τ : Time}

open Comparison.Endpoint Comparison.Shape
variable {f : Line} {z z₁ z₂ : ℝ}

open Geodesics
variable {F : Intrinsic.Passage} {ξ : Timeline} {w : ℝ} {l₀ : ℕ → ℕ}

namespace ShapeLimit

def weightAt (τ : Time) (n : ℕ) (u r : ℝ) :=
  Comparison.Shape.weight (steps n τ) (steps n τ) (position n u) r

def room (W₀ : Curve) (τ : Time) (u r : ℝ) := 4*(r+log (2+|u|/W₀ τ))

theorem room_large (hl : Converges ρ κ A₀ W₀ σ ν) (τ : Time) (u : ℝ) (hr : 1 ≤ r) :
    ∀ᶠ j in atTop, weightAt τ (κ j) u r ≤ room W₀ τ u r := by
  have hw := hl.width_pos τ
  have ht := ((hl.point u).abs.div (hl.rounded τ width hl.space) hw.ne').const_add 2
  have he := (ht.log (by positivity)).const_add (r+log 3)
  have hl' : r+log 3+log (2+|u|/W₀ τ) < room W₀ τ u r := by
    rw [room]
    linarith only [hr,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3),
      log_two_add (by positivity : 0 ≤ |u|/W₀ τ)]
  filter_upwards [hl.positive,(hl.steps_large τ).eventually_gt_atTop 0,
    he.eventually_lt_const hl'] with j hn hk h
  have hw' := spatialWidth_pos (Nat.cast_pos.mpr hn)
  simp only [Pi.div_apply,point,abs_div,abs_of_pos hw',div_div_div_cancel_right₀ hw'.ne'] at h
  have hk' : 0 < (steps (κ j) τ : ℝ) := Nat.cast_pos.mpr hk
  rw [weightAt,Comparison.Shape.weight,NNReal.coe_natCast,div_self hk'.ne',
    show (2:ℝ)+1=3 by norm_num]
  exact h.le

def event (ε C p r : ℝ) (τ : Time) (n : ℕ) :=
  Master (1/2) ε C p gridTimes (steps n τ) r

theorem estimate (h : event ε C p r τ n ξ) (hk : 0 < steps n τ)
    (x y : ℝ) (hu : u = x ∨ u = y) (hR : weightAt τ n u r ≤ R) :
    Estimate (1/2) ε (steps n τ) (C*R) (C*R^p*beta (steps n τ))
      (position n x) (position n y) (ξ (0,steps n τ)) := by
  have ha : (0:ℝ) ∈ gridTimes := by simpa using Geodesics.mem_grid 0
  have hd : (steps n τ:ℝ) ∈ gridTimes := by simpa using Geodesics.mem_grid (steps n τ)
  have hh : 0 < (steps n τ:ℝ) := Nat.cast_pos.mpr hk
  have he : duration 0 (steps n τ) = steps n τ := by simp [duration]
  have ho : spanScale 0 (steps n τ) = steps n τ := by
    rw [spanScale,he,max_eq_right (by exact_mod_cast hk : (1:ℝ≥0) ≤ steps n τ)]
  have hm := h ha hd (by rw [NNReal.coe_natCast];linarith) hh
    (by rw [NNReal.coe_natCast]) (position n x) (position n y) R
  rw [he,ho] at hm
  apply hm
  rcases hu with rfl|rfl
  · exact Or.inl hR
  · exact Or.inr hR

theorem window (h : event ε C p r τ n ξ) (hn : 0 < n) (hk : 0 < steps n τ)
    (x y : ℝ) (hu : u = x ∨ u = y) (hR : weightAt τ n u r ≤ R)
    (ht : C*R ≤ ((steps n τ:ℝ≥0):ℝ)) (hx : |(position n y:ℝ)-position n x| ≤
      1/2 * ((steps n τ:ℝ≥0):ℝ)) :
    |Intrinsic.field n (spatialWidth n) (beta n) ξ
      (vert (stepTime n τ) (point n x) (point n y)) + charge n τ x y| ≤
      ε*charge n τ x y + C*R^p*(beta (steps n τ)/beta n) := by
  have he := estimate h hk x y hu hR
  have h₁ := he.lower (he.truePath hx ht)
  have h₂ := he.upper hx
  rw [grid hn hk,charge,← add_div,abs_div,abs_of_pos (beta_pos n),
    ← mul_div_assoc,← mul_div_assoc,← add_div,div_le_div_iff_of_pos_right (beta_pos _)]
  rw [NNReal.coe_natCast] at h₁ h₂
  exact abs_le.mpr ⟨by linarith only [h₂],by linarith only [h₁]⟩

end ShapeLimit

end
end KPZ.Profiles
