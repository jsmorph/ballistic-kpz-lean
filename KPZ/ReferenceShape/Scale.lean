module

public import KPZ.ReferenceShape.Interval
public import KPZ.Reference.Approximation

@[expose] public section

namespace KPZ.ReferenceShape

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability
open Reference Set Comparison.Endpoint
open Response (walk)

variable {m : ℕ} {i j k : ℤ} {x y z r s d t u v : ℝ} {a b c : Rate}
open ReferenceSpatial ReferenceCompact

variable {l : ℤ} {D R : ℝ} {w : State}
open Profiles KPZDirectedLandscape Intrinsic Drift Geodesics

variable {τ : Time} {Q : FieldLaw} {γ : ProbabilityMeasure Realization} {n : ℕ}

def layers (τ : Time) (n : ℕ) := 2*half τ.val n

def terminal (τ : Time) (y : ℝ) (n : ℕ) : ℤ := half τ.val n + site y n

def charge (τ : Time) (y : ℝ) (n : ℕ) :=
  quadratic (layers τ n) (terminal τ y n) / (2*n)

theorem layers_limit (τ : Time) :
    Tendsto (fun n : ℕ => (layers τ n:ℝ)/n^3) atTop (𝓝 τ.val) := by
  have ht := (half_limit τ.property.le).const_mul 2
  simpa only [layers,Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc',mul_div_cancel₀ _
    (by norm_num : (2:ℝ) ≠ 0)] using ht

theorem charge_limit (τ : Time) (y : ℝ) :
    Tendsto (charge τ y) atTop (𝓝 (y^2/τ.val)) := by
  have ht := ((site_limit y).pow 2).div (layers_limit τ) τ.property.ne'
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Pi.div_apply,charge,quadratic,layers,terminal,Nat.cast_mul,Nat.cast_ofNat,Int.cast_add,
    Int.cast_natCast]
  rw [show 2*((half τ.val n:ℝ)+site y n)-2*half τ.val n = 2*site y n by ring]
  field_simp

theorem room_for_time (τ : Time) :
    ∀ᶠ n : ℕ in atTop, (canonicalHeight τ*n)^3 ≤ 2*layers τ n ∧
      (layers τ n:ℝ) ≤ 2*(canonicalHeight τ*n)^3 := by
  have ht := layers_limit τ
  have hp : 0 < τ.val := τ.property
  filter_upwards [ht.eventually_const_lt (show τ.val/2 < τ.val by linarith only [hp]),
    ht.eventually_lt_const (show τ.val < 2*τ.val by linarith only [hp]),eventually_gt_atTop 0]
    with n hl hu hn
  rw [mul_pow,canonicalHeight_cube]
  rw [lt_div_iff₀ (by positivity)] at hl
  rw [div_lt_iff₀ (by positivity)] at hu
  constructor <;> linarith only [hl,hu]

end
end KPZ.ReferenceShape
