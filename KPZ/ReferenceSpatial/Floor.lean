module

public import KPZ.ReferenceSpatial.Reduction
public import KPZ.ReferenceSpatial.Confinement
public import KPZ.ReferenceShape.Scaled

@[expose] public section

namespace KPZ.ReferenceSpatial

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability Reference Set

open Profiles Drift Comparison.Endpoint ReferenceShape

theorem lattice_floor (τ : Time) {u : ℝ} (hu : 1 ≤ u) :
    ∀ᶠ n : ℕ in atTop, Except field (36*exp (-u))
      (fun z => -2*((15000128*u^(2:ℝ))*(2*canonicalHeight τ*n)) ≤
        Reference.point z 0 (2*half τ.val n) (half τ.val n)) := by
  have hw := canonicalWidth_pos τ
  have ha := canonicalHeight_pos τ
  have he := fixed_interval τ hu 0 (by norm_num : (1:ℝ) ≤ 2)
    (by rw [abs_zero]; positivity) (by rw [zero_add,abs_of_pos hw]; linarith)
  filter_upwards [he,eventually_gt_atTop 0] with n hn hp
  refine hn.imp fun z hz => ?_
  specialize hz 0 ⟨le_rfl,by linarith⟩
  have h₀ : charge τ 0 n = 0 := by
    simp [charge,quadratic,layers,ReferenceShape.terminal,site]
  rw [h₀,add_zero] at hz
  have hl := (abs_le.mp hz).1
  simp only [Reference.kernel,site,zero_mul,Int.floor_zero,add_zero] at hl
  rw [le_div_iff₀ (by positivity)] at hl
  rw [rpow_two]
  unfold slack at hl
  apply le_trans _ hl
  linarith only [mul_le_mul_of_nonneg_right (one_le_pow₀ hu (n := 2))
    (show 0 ≤ canonicalHeight τ*n by positivity),show 0 ≤ canonicalHeight τ*n by positivity]

end
end KPZ.ReferenceSpatial
