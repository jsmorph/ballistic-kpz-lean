module

public import KPZ.SchurGram.Steps
public import KPZ.Laguerre.Mesh

@[expose] public section

namespace KPZ.Schur

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open Set Matrix Triangle
variable {n m : ℕ} {u : ℝ} {f : Fin n → ℝ → ℝ} {x : Row n}
open Laguerre
open Triangle (threshold)

theorem scaled_det (hm : 0 < m) (s : ℝ) :
    measureFredholmDet (volume.restrict (Ioi (0:ℝ))) (scaled m s) =
      (1 - block m (threshold m s)).det :=
  step_det m (entry (threshold m s)) (delta_pos hm)

theorem scaled_measurable (m : ℕ) (s : ℝ) :
    Measurable (Function.uncurry (scaled m s)) := by
  let g (p : ℕ × ℕ) : ℝ :=
    if p.1 < m ∧ p.2 < m then entry (threshold m s) (m-1-p.1) (m-1-p.2) / delta m else 0
  exact (measurable_of_countable g).comp
    (((measurable_fst.div_const (delta m)).nat_floor).prodMk
      ((measurable_snd.div_const (delta m)).nat_floor))

theorem determinant_clip (K : ℝ → ℝ → ℝ) :
    measureFredholmDet (volume.restrict (Ioi (0:ℝ))) (fun x y => K (max x 0) (max y 0)) =
      measureFredholmDet (volume.restrict (Ioi 0)) K := by
  rw [measureFredholmDet_def,measureFredholmDet_def]
  apply tsum_congr
  intro k
  congr 1
  rw [measureFredholmTerm_def,measureFredholmTerm_def]
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  have hp (i : Fin k) : ∀ᵐ x ∂Measure.pi (fun _ : Fin k => μ), 0 ≤ x i :=
    Measure.tendsto_eval_ae_ae.eventually ((ae_restrict_mem measurableSet_Ioi).mono
      (fun _ hx => le_of_lt hx))
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr hp] with x hx
  simp only [max_eq_left (hx _)]

theorem threshold_nonneg (s : ℝ) : ∀ᶠ m in atTop, 0 ≤ threshold m s := by
  have hc : Tendsto cubeScale atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  have hh : Tendsto c atTop atTop :=
    hc.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ≥0) < 4))
  have hu := (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hh
  filter_upwards [hu.eventually_ge_atTop (-s),eventually_gt_atTop 0] with m hm hp
  change -s ≤ c m ^2 at hm
  have he : c m ^3 = (4:ℝ)*m := by simpa [c] using cubeScale_cube (4*m)
  change 0 ≤ 4*(m:ℝ)+s*c m
  rw [← he]
  linarith only [mul_le_mul_of_nonneg_right hm (c_pos hp).le]

end
end KPZ.Schur
