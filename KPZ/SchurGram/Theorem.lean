module

public import KPZ.SchurGram.Clip

@[expose] public section

namespace KPZ.Schur

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open Set Matrix Triangle
variable {n m : ℕ} {u : ℝ} {f : Fin n → ℝ → ℝ} {x : Row n}
open Laguerre
open Triangle (threshold)

theorem fredholm_limit {F : ℕ → ℝ → ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    (hm : ∀ n, Measurable (Function.uncurry (F n)))
    (ht : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y →
      Tendsto (fun n => F n x y) atTop (𝓝 (G x y)))
    (hb : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      |F n x y| ≤ C*exp (-x-y)) :
    Tendsto (fun n => measureFredholmDet (volume.restrict (Ioi (0:ℝ))) (F n)) atTop
      (𝓝 (measureFredholmDet (volume.restrict (Ioi 0)) G)) := by
  obtain ⟨C,hC,hb⟩ := hb
  obtain ⟨N,hN⟩ := eventually_atTop.mp hb
  let K (n : ℕ) (x y : ℝ) := F (n+N) (max x 0) (max y 0)
  let K₀ (x y : ℝ) := G (max x 0) (max y 0)
  have he (n : ℕ) : Measurable (Function.uncurry (K n)) :=
    (hm (n+N)).comp ((measurable_fst.max measurable_const).prodMk
      (measurable_snd.max measurable_const))
  have hu (n : ℕ) (x y : ℝ) : |K n x y| ≤ (C*exp (-x))*exp (-y) := by
    rw [mul_assoc,← exp_add]
    apply le_trans (hN (n+N) (by omega) _ _ (le_max_right x 0) (le_max_right y 0))
    gcongr
    linarith only [le_max_left x 0,le_max_left y 0]
  have hv : Integrable (fun x : ℝ => C*exp (-x)*exp (-x)) (volume.restrict (Ioi 0)) := by
    simp_rw [mul_assoc,← exp_add,show ∀ x : ℝ, -x + -x = -2*x by intro x; ring]
    exact (integrableOn_exp_mul_Ioi (by norm_num : (-2:ℝ) < 0) 0).const_mul _
  have hl (x y : ℝ) : Tendsto (fun n => K n x y) atTop (𝓝 (K₀ x y)) :=
    (tendsto_add_atTop_iff_nat N).mpr (ht (le_max_right x 0) (le_max_right y 0))
  have hh := tendsto_measureFredholmDet_of_dominated (w₁ := fun x => C*exp (-x))
    (w₂ := fun y => exp (-y)) he (fun _ => by positivity) (fun _ => by positivity)
    hu hv hl
  rw [← tendsto_add_atTop_iff_nat N]
  simpa only [K,K₀,determinant_clip] using hh

theorem convergence (s : ℝ)
    (ht : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y →
      Tendsto (fun m => scaled m s x y) atTop (𝓝 (Real.airyAi (x+y+s))))
    (hb : ∃ C : ℝ, 0 < C ∧ ∀ᶠ m in atTop, ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      |scaled m s x y| ≤ C*exp (-x-y)) :
    Tendsto (fun m => (1 - block m (threshold m s)).det) atTop (𝓝 (airyHankelCdf s)) := by
  rw [airyHankelCdf_eq_measureFredholmDet]
  exact (fredholm_limit (F := fun m => scaled m s) (G := fun x y => Real.airyAi (x+y+s))
    (fun m => scaled_measurable m s) ht hb).congr'
    ((eventually_gt_atTop 0).mono fun _ hm => scaled_det hm s)

end
end KPZ.Schur
