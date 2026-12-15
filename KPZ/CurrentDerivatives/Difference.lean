module

public import KPZ.CurrentDerivatives.Control

@[expose] public section

namespace KPZ.CurrentDerivatives

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal ContDiff
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift ThreeJump Set
noncomputable section

variable {σ : LineLaw} {ν : FieldLaw} {τ : Time}
  {w : Pair} {f g : Line} {F : Passage}
  {a b c d p q r s t u R L C D M K : ℝ} {i j k m n : ℕ} {x y v z : Slopes}

open Comparison.Endpoint
open Response (NormBound)
variable {A T : ℝ≥0}

private theorem rare {φ ψ : Pair → ℝ} {μ : Measure Pair} [IsProbabilityMeasure μ]
    (hφ : NormBound μ φ 4 K) (hψ : NormBound μ ψ 4 K) (hC : 1 ≤ C)
    (he : Except μ (C*exp (-u)) (fun w => φ w = ψ w)) :
    NormBound μ (φ-ψ) 2 (2*K*C*exp (-u/4)) := by
  have h := hφ.sub hψ (by norm_num)
  have h₀ := NormBound.const μ (show (0:ℝ) ≤ 0 from le_rfl)
  have hr := Jump.rare h.sq h₀ (by positivity) (Jump.exp_error hC he)
    (fun w hw => by simp [hw])
  have hk := hφ.nonneg
  have h₁ := (h.down (by norm_num : (2:ℝ≥0∞) ≤ 4)).finite
  refine ⟨h₁,?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    h₁.aestronglyMeasurable]
  norm_num [Real.norm_eq_abs]
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num
  simp only [Pi.pow_apply,integral_zero,sub_zero,add_zero] at hr
  apply (le_abs_self _).trans (hr.trans ?_)
  rw [mul_pow,mul_pow,sq (exp _),← exp_add,show -u/4 + -u/4 = -u/2 by ring,
    show K+K = 2*K by ring,mul_assoc]
  gcongr
  exact le_self_pow₀ hC (by decide)

namespace Bounds

variable (b : Bounds σ ν m A T)
  (ht : τ.val ≤ T) (hx : ‖x‖ ≤ A)

def radius (τ : Time) (u : ℝ) := b.C*u^b.p*canonicalWidth τ

theorem radius_pos (τ : Time) (hu : 1 ≤ u) : 0 < b.radius τ u :=
  mul_pos (mul_pos (zero_lt_one.trans_le b.large)
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le hu) _)) (canonicalWidth_pos τ)

theorem radius_mono (τ : Time) (hu : 1 ≤ u) (huv : u ≤ t) :
    b.radius τ u ≤ b.radius τ t :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (zero_le_one.trans hu) huv (zero_le_one.trans b.power))
    (zero_le_one.trans b.large)) (canonicalWidth_pos τ).le

include ht hx

theorem full_difference (hu : 1 ≤ u) :
    NormBound (σ.prod ν : Measure Pair)
      (window τ m (b.radius τ u) x - value τ m x) 2
      (2*(b.K*canonicalHeight τ^m)*b.C*exp (-u/4)) := by
  apply rare (b.finite ht hx (b.radius_pos τ hu).le) (b.full ht hx) b.large
  exact (b.event ht hx hu).imp fun _ hw => window_exact hw le_rfl m

theorem window_difference (hu : 1 ≤ u) (huv : u ≤ t) :
    NormBound (σ.prod ν : Measure Pair)
      (window τ m (b.radius τ t) x - window τ m (b.radius τ u) x) 2
      (2*(b.K*canonicalHeight τ^m)*b.C*exp (-u/4)) := by
  have hr := b.radius_pos τ hu
  have hr' := b.radius_mono τ hu huv
  apply rare (b.finite ht hx (hr.le.trans hr')) (b.finite ht hx hr.le) b.large
  exact (b.event ht hx hu).imp fun _ hw =>
    (window_exact hw hr' m).trans (window_exact hw le_rfl m).symm

theorem converge (hu : 1 ≤ u) :
    Tendsto (fun n : ℕ => mean σ ν (window τ m (b.radius τ (u+n))) x)
      atTop (𝓝 (mean σ ν (value τ m) x)) := by
  have hz : Tendsto (fun n : ℕ => (u+n)/4) atTop atTop :=
    (tendsto_atTop_add_const_left _ u tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num)
  have he := (tendsto_exp_neg_atTop_nhds_zero.comp hz).const_mul
    (2*(b.K*canonicalHeight τ^m)*b.C)
  rw [mul_zero] at he
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [he.eventually_lt_const hε] with n hn
  have hv : 1 ≤ u + n := hu.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have h₁ := (b.finite ht hx (b.radius_pos τ hv).le).finite.integrable (by norm_num)
  have h₂ := (b.full ht hx).finite.integrable (by norm_num)
  rw [Real.dist_eq,mean,mean,← integral_sub h₁ h₂]
  exact ((b.full_difference ht hx hv).mean (by norm_num)).trans_lt
    (by simpa only [Function.comp_apply,neg_div] using hn)

end Bounds

end
end KPZ.CurrentDerivatives
