module

public import KPZ.Profiles.Scales
public import KPZ.Profiles.Moving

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

def vert (τ : Time) (x y : ℝ) : R4up := ⟨(x,0,y,τ.val),τ.property⟩

@[fun_prop] theorem continuous_vert :
    Continuous (fun t : Time × ℝ × ℝ => vert t.1 t.2.1 t.2.2) := by
  unfold vert
  fun_prop

theorem grid (hn : 0 < n) (ht : 0 < steps n τ) (ξ : Timeline) (x y : ℝ) :
    Intrinsic.field n (spatialWidth n) (beta n) ξ
      (vert (stepTime n τ) (point n x) (point n y)) =
    -Q0 (steps n τ) (position n x) (position n y) (ξ (0,steps n τ))/beta n := by
  have h : (0:ℤ) < steps n τ := Nat.cast_pos.mpr ht
  have hv := Intrinsic.field_grid (i := (position n x,0,position n y,steps n τ)) hn
    (spatialWidth_pos (Nat.cast_pos.mpr hn)) (beta n) h ξ
  rw [Intrinsic.value,Pi.smul_apply,smul_eq_mul,Intrinsic.raw,ite_eq_left h] at hv
  have he : (⟨embed (spatialWidth n) n (position n x,0,position n y,steps n τ),
      div_lt_div_of_pos_right (Int.cast_lt.mpr h) (Nat.cast_pos.mpr hn)⟩ : R4up) =
      vert (stepTime n τ) (point n x) (point n y) := by
    ext <;> simp [point,vert,embed,stepTime_val hn ht]
  rw [he] at hv
  rw [hv]
  simp only [Int.cast_zero,Int.cast_natCast,duration,sub_zero,toNNReal_natCast]
  ring

def charge (n : ℕ) (τ : Time) (x y : ℝ) :=
  bill (1/2) (steps n τ) ((position n y:ℝ)-position n x) / beta n

theorem speed_eq (hn : 0 < n) (τ : Time) (x y : ℝ) :
    ((position n y:ℝ)-position n x)/(steps n τ:ℝ) =
      angularWidth n*((point n y-point n x)/((steps n τ:ℝ)/n)) := by
  have ha := angularWidth_pos (Nat.cast_pos.mpr hn)
  have h : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  simp only [point,spatialWidth,NNReal.coe_natCast]
  field_simp

theorem charge_eq (hn : 0 < n) (τ : Time) (x y : ℝ) :
    charge n τ x y = steps n τ/n * cost n ((point n y-point n x)/((steps n τ:ℝ)/n)) := by
  have h : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  simp only [charge,bill,cost,ContinuousMap.coe_mk,speed_eq hn]
  field_simp

variable (hl : Converges ρ κ A₀ W₀ σ ν)
include hl

theorem vertex (τ : Time) (x y : ℝ) :
    Tendsto (fun j => vert (stepTime (κ j) τ) (point (κ j) x) (point (κ j) y))
      atTop (𝓝 (vert τ x y)) :=
  (continuous_vert.tendsto (τ,x,y)).comp
    ((hl.stepTime_limit τ).prodMk_nhds ((hl.point x).prodMk_nhds (hl.point y)))

theorem fee (hd : CostLimit κ f) (τ : Time) (x y : ℝ) :
    Tendsto (fun j => charge (κ j) τ x y) atTop (𝓝 (τ.val*f ((y-x)/τ.val))) := by
  have ha : Tendsto (fun j => cost (κ j)) atTop (𝓝 f) := hd
  exact ((hl.steps_ratio τ).mul (ha.eval (((hl.point y).sub (hl.point x)).div
    (hl.steps_ratio τ) (ne_of_gt τ.property)))).congr'
    (hl.positive.mono fun j hj => (charge_eq hj τ x y).symm)

theorem cone (τ : Time) (x y : ℝ) :
    ∀ᶠ j in atTop, |(position (κ j) y:ℝ)-position (κ j) x| ≤
      1/2 * ((steps (κ j) τ:ℝ≥0):ℝ) := by
  have ha : Tendsto (fun j => angularWidth (κ j)) atTop (𝓝 0) :=
    (tendsto_nhds_of_tendsto_nhdsWithin angular_contraction.angular_tendsto).comp
      (tendsto_natCast_atTop_atTop.comp hl.large)
  have hg := (ha.mul (((hl.point y).sub (hl.point x)).div (hl.steps_ratio τ)
    (ne_of_gt τ.property))).abs
  rw [zero_mul,abs_zero] at hg
  filter_upwards [hl.positive,(hl.steps_large τ).eventually_gt_atTop 0,
    hg.eventually_le_const (half_pos zero_lt_one)] with j hn ht h
  have ht' : 0 < (steps (κ j) τ:ℝ) := Nat.cast_pos.mpr ht
  rw [NNReal.coe_natCast,← div_le_iff₀ ht',← abs_of_pos ht',← abs_div,speed_eq hn]
  exact h

end ShapeLimit

end
end KPZ.Profiles
