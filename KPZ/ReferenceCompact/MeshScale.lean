module

public import KPZ.ReferenceCompact.Closure

@[expose] public section

namespace KPZ.ReferenceCompact

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability Reference ReferenceSpatial ReferenceShape Set Comparison.Endpoint
open Response (walk)

variable {i j k l : ℤ} {n m r s t : ℕ} {a b c d p q u v x y A B C D K M R : ℝ}
  {z z' : Environment}
variable {α β : Rate} {w : State}
variable {X : ℝ}
variable {a₀ a₁ b₀ b₁ i₀ i₁ j₀ j₁ : ℤ}
open Interpolation
variable {v₀ v₁ : Vertex}
open KPZDirectedLandscape
open scoped Intrinsic
open Intrinsic (Passage)
open KPZDirectedLandscape.FieldProbability
variable {Q : FieldLaw} {L : Set R4up} {δ ε : ℝ} {κ : ℕ → ℕ} {F : Passage}
variable {ι : Type*} {ℓ : Filter ι} {N : ι → ℕ} {Z : ι → Environment}
  {qx : R4up} {V : ι → Vertex} {t₀ t₁ t₂ : ℝ}
variable {γ : ProbabilityMeasure Draw}
open Geodesics
open Profiles (Time)
open Drift (canonicalWidth canonicalWidth_pos)
variable {τ : Time} {f : Track} {g : ℝ → ℝ} {s₁ s₂ : ℝ}
open Drift (canonicalHeight canonicalHeight_pos canonicalWidth_sq canonicalHeight_cube QuadraticShape)
open Profiles (ShapeAt)
open Drift (squareCost squareCost_apply)
variable {e : ℕ → ℝ} {N₀ : ℕ}

def step (n : ℕ) : ℝ := (1/8:ℝ)^n

theorem step_pos (n : ℕ) : 0 < step n := by unfold step; positivity

theorem step_le (n : ℕ) : step n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

theorem step_succ (n : ℕ) : 8*step (n+1) = step n := by
  unfold step
  rw [pow_succ]
  ring

theorem step_limit : Tendsto step atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem height_bounds (hl : step n ≤ τ.val) (hu : τ.val ≤ 8*step n) :
    (1/2:ℝ)^n ≤ canonicalHeight τ ∧ canonicalHeight τ ≤ 2*(1/2:ℝ)^n := by
  have hp := canonicalHeight_pos τ
  have he : ((1/2:ℝ)^n)^3 = step n := by
    rw [← pow_mul,mul_comm,pow_mul]
    norm_num [step]
  constructor
  · rw [← pow_le_pow_iff_left₀ (by positivity) hp.le (by decide : 3 ≠ 0),
      he,canonicalHeight_cube]
    exact hl
  rw [← pow_le_pow_iff_left₀ hp.le (by positivity) (by decide : 3 ≠ 0),
    mul_pow,he,canonicalHeight_cube]
  norm_num
  exact hu

def cost (K C p : ℝ) (n : ℕ) :=
  (2*C*(106+K)^p) * (((n:ℝ)+1)^⌈p⌉₊*(1/2:ℝ)^n)

theorem cost_nonneg (hk : 0 ≤ K) (hc : 1 ≤ C) (p : ℝ) (n : ℕ) : 0 ≤ cost K C p n := by
  unfold cost
  positivity

theorem cost_summable (K C p : ℝ) : Summable (cost K C p) := by
  have hs := (summable_nat_add_iff 1).mpr (summable_pow_mul_geometric_of_norm_lt_one
    ⌈p⌉₊ (r := (1/2:ℝ)) (by norm_num))
  refine (hs.mul_left (4*C*(106+K)^p)).congr fun n => ?_
  rw [cost,Nat.cast_add,Nat.cast_one,pow_succ]
  ring

theorem log_bound (hk : 0 ≤ K) (hx : |x| ≤ K) (hl : (1/2:ℝ)^n ≤ canonicalHeight τ) :
    log (2+|x|/canonicalWidth τ) ≤ K+2+4*n := by
  have hw := canonicalWidth_pos τ
  have h₁ : (1/4:ℝ)^n ≤ canonicalWidth τ := by
    rw [canonicalWidth_sq,show (1/4:ℝ) = (1/2)^2 by norm_num,← pow_mul,mul_comm,pow_mul]
    exact pow_le_pow_left₀ (by positivity) hl _
  have h₂ : |x|/canonicalWidth τ ≤ K*4^n := by
    refine le_trans (b := K / ((1/4:ℝ)^n)) ?_ ?_
    · gcongr
    rw [div_pow,one_pow,one_div,div_inv_eq_mul]
  have h₃ : 2+|x|/canonicalWidth τ ≤ (K+2)*4^n := by
    linarith only [h₂,one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n := n)]
  refine (log_le_log (by positivity) h₃).trans ?_
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
  linarith only [log_le_self (show 0 ≤ K+2 by positivity),
    mul_le_mul_of_nonneg_left (log_le_self (by norm_num : (0:ℝ) ≤ 4)) (Nat.cast_nonneg n)]

theorem term_le_cost (hk : 0 ≤ K) (hc : 1 ≤ C) (hp : 1 ≤ p)
    (hl : step n ≤ τ.val) (hu : τ.val ≤ 8*step n) (hx : |x| ≤ K) :
    C*(100*((n:ℝ)+1)+log (2+|x|/canonicalWidth τ))^p*canonicalHeight τ ≤ cost K C p n := by
  obtain ⟨h₁,h₂⟩ := height_bounds hl hu
  have hh := canonicalHeight_pos τ
  have hw := canonicalWidth_pos τ
  have h₃ := log_bound hk hx h₁
  have h₄ : 0 ≤ log (2+|x|/canonicalWidth τ) :=
    log_nonneg (by linarith only [show 0 ≤ |x|/canonicalWidth τ by positivity])
  have h₅ : 100*((n:ℝ)+1)+log (2+|x|/canonicalWidth τ) ≤ (106+K)*(n+1) := by
    linarith only [h₃,Nat.cast_nonneg (α := ℝ) n,mul_nonneg hk (Nat.cast_nonneg n)]
  apply le_trans (b := C*((106+K)*(n+1))^p*(2*(1/2:ℝ)^n))
  · gcongr
  rw [Real.mul_rpow (by positivity) (by positivity),cost]
  have he : ((n:ℝ)+1)^p ≤ ((n:ℝ)+1)^⌈p⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by simp) (Nat.le_ceil _)
  trans C*((106+K)^p*((n:ℝ)+1)^⌈p⌉₊)*(2*(1/2:ℝ)^n)
  · gcongr
  exact le_of_eq (by ring)

end
end KPZ.ReferenceCompact
