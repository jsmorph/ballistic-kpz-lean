module

public import KPZ.CurrentDerivatives.Difference

@[expose] public section

namespace KPZ.CurrentDerivatives

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal ContDiff
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift ThreeJump Set
noncomputable section

variable {σ : LineLaw} {ν : FieldLaw} {τ : Time}
  {w : Pair} {f g : Line} {F : Passage}
  {a c d p q r s t u R L C D M K : ℝ} {i j k m n : ℕ} {x y v z : Slopes}

private theorem absorb (ha : 0 ≤ a) :
    ∃ M : ℝ, 0 < M ∧ ∀ u : ℝ, 1 ≤ u → u^a * exp (-u/8) ≤ M := by
  obtain ⟨r,hr⟩ := eventually_atTop.1
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a (1/8) (by norm_num)).eventually_lt_const
      zero_lt_one)
  let z := max 1 r
  have hz := le_max_left (1:ℝ) r
  have hz' : 0 < z := zero_lt_one.trans_le hz
  refine ⟨z^a,by positivity,fun u hu => ?_⟩
  rcases le_total u r with h|h
  · exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr
      (by linarith)) |>.trans (Real.rpow_le_rpow (zero_le_one.trans hu)
      (h.trans (le_max_right _ _)) ha)
  rw [show -u/8 = -(1/8)*u by ring]
  exact (hr u h).le.trans (Real.one_le_rpow hz ha)

private theorem remove_power (hC : 1 ≤ C) (hp : 1 ≤ p) (k : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ u : ℝ, 1 ≤ u →
      (√(C*(u+1)^p))^k * exp (-u/4) ≤ M * exp (-u/8) := by
  obtain ⟨M,hM,hm⟩ := absorb (show 0 ≤ p*k by positivity)
  refine ⟨(C*(2:ℝ)^p)^k*M,by positivity,fun u hu => ?_⟩
  have hu' := zero_lt_one.trans_le hu
  have h₁ := one_le_mul_of_one_le_of_one_le hC
    (Real.one_le_rpow (show 1 ≤ u+1 by linarith) (zero_le_one.trans hp))
  have h₂ : √(C*(u+1)^p) ≤ C * ((2:ℝ)*u)^p := by
    have h₀ : √(C*(u+1)^p) ≤ C*(u+1)^p := by
      rw [Real.sqrt_le_iff]
      exact ⟨zero_le_one.trans h₁,le_self_pow₀ h₁ (by decide)⟩
    apply h₀.trans
    gcongr
    linarith
  rw [Real.mul_rpow (by norm_num) hu'.le,← mul_assoc] at h₂
  have h₃ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sqrt_nonneg _) h₂ k)
    (exp_pos (-u/4)).le
  rw [mul_pow,← Real.rpow_mul_natCast hu'.le,mul_assoc,show -u/4 = -u/8 + -u/8 by ring,
    exp_add,← mul_assoc (u^_)] at h₃
  rw [show -u/4 = -u/8 + -u/8 by ring,exp_add]
  apply h₃.trans
  rw [mul_assoc _ M]
  gcongr
  exact hm u hu

def scale (τ : Time) (m k : ℕ) := (canonicalHeight τ)^m * (√(canonicalWidth τ))^k

theorem scale_pos (τ : Time) (m k : ℕ) : 0 < scale τ m k :=
  mul_pos (pow_pos (canonicalHeight_pos τ) _) (pow_pos (sqrt_pos.mpr (canonicalWidth_pos τ)) _)

private theorem integrable_window (h : Normalized σ ν) (τ : Time) (m : ℕ)
    (hR : 0 ≤ R) (x : Slopes) : Integrable (window τ m R x) (σ.prod ν : Measure Pair) := by
  obtain ⟨b⟩ := bounds h m ⟨‖x‖,norm_nonneg _⟩ ⟨τ.val,τ.property.le⟩
  exact (b.finite (τ := τ) le_rfl (x := x) le_rfl hR).finite.integrable (by norm_num)

def finiteMean (σ : LineLaw) (ν : FieldLaw) (τ : Time) (m : ℕ) (R : ℝ) :=
  mean σ ν (window τ m R)

namespace Bounds

variable {A T : ℝ≥0} (b : Bounds σ ν m A T) (ht : τ.val ≤ T)

include b ht

theorem smooth_window (hR : 0 ≤ R) : ContDiff ℝ ∞ (finiteMean σ ν τ m R) :=
  (window_local τ m hR (le_max_left R 1)).smooth b.normalized.brownian
    (zero_lt_one.trans_le (le_max_right _ _))
    ((b.finite ht (by simp : ‖(0:Slopes)‖ ≤ A) hR).down (by norm_num))

theorem window_derivative (hR : 0 ≤ R) (hr : R ≤ L) (hL : 0 < L) (hx : ‖x‖ ≤ A) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (finiteMean σ ν τ m R) x‖ ≤
      (√L)^k * (constant k * (b.K * canonicalHeight τ ^ m)) :=
  (window_local τ m hR hr).bound b.normalized.brownian hL
    ((b.finite ht hx hR).down (by norm_num)) k

omit ht in
theorem adjacent (k : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {τ : Time}, τ.val ≤ T → ∀ {x : Slopes}, ‖x‖ ≤ A →
      ∀ {u : ℝ}, 1 ≤ u →
        ‖iteratedFDeriv ℝ k (finiteMean σ ν τ m (b.radius τ (u+1)) -
          finiteMean σ ν τ m (b.radius τ u)) x‖ ≤
            D * scale τ m k * exp (-u/8) := by
  obtain ⟨M,hM,hm⟩ := remove_power b.large b.power k
  have hc := zero_lt_one.trans_le b.large
  have hk := b.pos
  have hd := constant_nonneg k
  refine ⟨M * (constant k * (2*b.K*b.C)) + 1,by positivity,?_⟩
  intro τ ht x hx u hu
  let R := b.radius τ u
  let S := b.radius τ (u+1)
  have h₁ : 0 < R := b.radius_pos τ hu
  have h₂ : R ≤ S := b.radius_mono τ hu (le_add_of_nonneg_right zero_le_one)
  have h₃ := h₁.trans_le h₂
  have hv := ((window_local τ m h₃.le le_rfl).sub (window_local τ m h₁.le h₂)).bound
    b.normalized.brownian h₃ (b.window_difference ht hx hu (le_add_of_nonneg_right zero_le_one)) k
  have he : finiteMean σ ν τ m S - finiteMean σ ν τ m R =
      mean σ ν (window τ m S - window τ m R) := by
    funext y
    exact (integral_sub (integrable_window b.normalized τ m h₃.le y)
      (integrable_window b.normalized τ m h₁.le y)).symm
  rw [he]
  apply hv.trans
  have hs : S = b.C*(u+1)^b.p*canonicalWidth τ := rfl
  have hh := canonicalHeight_pos τ
  have hw := canonicalWidth_pos τ
  rw [hs,sqrt_mul (by positivity),mul_pow]
  calc
    _ = ((√(b.C*(u+1)^b.p))^k * exp (-u/4)) *
        ((√(canonicalWidth τ))^k * constant k * (2*(b.K*canonicalHeight τ^m)*b.C)) := by
      ring
    _ ≤ (M * exp (-u/8)) *
        ((√(canonicalWidth τ))^k * constant k * (2*(b.K*canonicalHeight τ^m)*b.C)) := by
      exact mul_le_mul_of_nonneg_right (hm u hu) (by positivity)
    _ = M * (constant k * (2*b.K*b.C)) * scale τ m k * exp (-u/8) := by
      unfold scale
      ring
    _ ≤ _ := by
      have hs' := scale_pos τ m k
      gcongr
      exact le_add_of_nonneg_right zero_le_one

end Bounds

end
end KPZ.CurrentDerivatives
