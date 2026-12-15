module

public import KPZ.ReferenceSpatial.Floor

@[expose] public section

namespace KPZ.ReferenceSpatial

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability Reference Set

variable {i j k l : ℤ} {n m r s t : ℕ} {a b c d p q u v x y h A B C D K M R : ℝ}
  {z z' : Environment}
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Spatial Comparison.Endpoint
variable {Q : FieldLaw} {τ : Time} {γ : ProbabilityMeasure Realization} {ι : Type} [Fintype ι]
variable {lft rgt : ι → ℝ} {L ε δ : ℝ}

theorem duration (hn : 1 ≤ canonicalHeight τ*n) :
    2*(half τ.val n:ℝ)+1 ≤ (2*canonicalHeight τ*n)^3 := by
  have ht : 0 < τ.val := τ.property
  have he : (half τ.val n:ℝ) ≤ τ.val/2*(n:ℝ)^3 := Nat.floor_le (by positivity : 0 ≤ (τ.val/2)*(n:ℝ)^3)
  have hs := one_le_pow₀ hn (n := 3)
  rw [mul_assoc,mul_pow,mul_pow,canonicalHeight_cube]
  rw [mul_pow,canonicalHeight_cube] at hs
  linarith only [hs,he]

theorem window (hn : 1 ≤ canonicalHeight τ*n) (hp : 1 ≤ p) (hu : 1 ≤ u) :
    4+2*threshold (C*u^p) (2*canonicalHeight τ*n) u ≤
      (8*C+7000)*u^p*canonicalWidth τ*n^2 := by
  have hw : 1 ≤ canonicalWidth τ*n^2 := by
    rw [canonicalWidth_sq,← mul_pow]
    exact one_le_pow₀ hn
  have hl := Real.self_le_rpow_of_one_le hu hp
  have hv : 4+8*(C*u^p+4*u+818) ≤ (8*C+7000)*u^p := by linarith only [hu,hl]
  have hh := mul_le_mul_of_nonneg_right hv (zero_le_one.trans hw)
  unfold threshold
  rw [canonicalWidth_sq] at hh hw ⊢
  linarith only [hw,hh]

theorem diagonal (ha : Approximation Q) (hq : QuadraticShape Q) : Diagonal := by
  obtain ⟨C,p,hC,hp,h⟩ := shape_floor hq
  refine ⟨8*C+7000,p,by linarith,hp,fun τ u hu => ?_⟩
  obtain ⟨γ,hγ⟩ := ha τ
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (canonicalHeight_pos τ)
  filter_upwards [lattice_floor hγ hC hp hu (h τ u hu),ht.eventually_ge_atTop 1]
    with n hs hn i
  change 1 ≤ canonicalHeight τ*n at hn
  have he := confinement (by linarith only [hn]) (duration hn) u hs i
  refine (he.mono ?_).imp fun _ hv => hv.mono (window hn hp hu)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le

theorem kernel (ha : Approximation Q) (hq : QuadraticShape Q) : Spatial.KernelBound Q :=
  reduction ha (diagonal ha hq)

end
end KPZ.ReferenceSpatial
