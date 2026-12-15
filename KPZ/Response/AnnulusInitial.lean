module

public import KPZ.Response.AnnulusResidual

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Annulus

open Calibration Fields Comparison.Endpoint Comparison.Shape Comparison.Motion

open scoped ENNReal
open Truncation Marks

namespace Grid

variable {n N : ℝ≥0} {e : Experiment} {x : ℤ} {y : Input} {a D L gap : ℝ}
    {g : Ratio} {b m : ℕ} {η : ℝ} {d : Constants g b η} {r : ℕ → ℝ≥0} {A : ℝ}

theorem initial_square (he : e.Separated) (n N : ℝ≥0) (hL : 1 ≤ L) (t : ℝ) :
    (∫⁻ y, accumulated N (initialCharge e n N L t) y ^ 2 ∂law) ≤
      ENNReal.ofReal (6*L^2*t) ^ 2 := by
  let C := ENNReal.ofReal (6*L^2)
  let F := (Set.Ioc (0:ℝ) t).indicator (fun _ => C)
  have hF : Measurable F := measurable_const.indicator measurableSet_Ioc
  have hh : (∫⁻ a in Set.Ioc (0:ℝ) N, F a) ≤ ENNReal.ofReal (6*L^2*t) := by
    refine (setLIntegral_le_lintegral _ _).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity)]
    simp [F,C,lintegral_indicator measurableSet_Ioc,Real.volume_Ioc]
  refine le_trans (square_minkowski (f := fun y a => ∑' x, initialCharge e n N L t x y a)
    (Measurable.tsum (initialCharge_measurable e n N L t)) hF ?_) (ENNReal.pow_le_pow_left hh)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
  rw [← show (∫⁻ _ : Input, F a ^ 2 ∂law) = F a ^ 2 by simp]
  refine lintegral_mono_ae ?_
  filter_upwards [(split_law N ha).quasiMeasurePreserving.ae (marked_at N a)] with y hp
  apply ENNReal.pow_le_pow_left
  by_cases ha' : a ≤ t
  · rw [show F a = C from Set.indicator_of_mem
      (show a ∈ Set.Ioc (0:ℝ) t from ⟨ha.1,ha'⟩) _]
    simp only [initialCharge,ha',ite_true]
    exact Experiment.clipped_sum he hL hp n
  · simp [initialCharge,ha']

variable (I : Grid d r m N)

theorem unpaid_square (he : e.Separated) (hL : 1 ≤ L) {u : ℝ≥0∞}
    (hu : (∫⁻ y, accumulated N (I.leftover e n L) y ^ 2 ∂law) ≤ u ^ 2) :
    (∫⁻ y, accumulated N (I.unpaid e n L) y ^ 2 ∂law) ≤
      (u + ENNReal.ofReal (6*L^2*(r (3*m+1)+1))) ^ 2 := by
  let t : ℝ := r (3*m+1)+1
  have h := initialCharge_measurable e n N L t
  refine le_trans ?_ (square_sum (accumulated_measurable N (I.leftover_measurable e n L))
    (accumulated_measurable N h) hu (initial_square he n N hL t))
  apply lintegral_mono
  intro y
  apply ENNReal.pow_le_pow_left
  unfold accumulated
  rw [← lintegral_add_left (Measurable.tsum (fun x =>
    (I.leftover_measurable e n L x).of_uncurry_left))]
  refine lintegral_mono fun a => ?_
  rw [← tsum_add]
  exact tsum_le_tsum fun x => le_tsub_add

def budget (d : Constants g b η) (m : ℕ) (L F : ℝ) :=
  1 + 6*L^2*(F+1) + m*(((7+2*d.Q)*F)^2*√d.V.toReal)*(6*L^2)

theorem integral_bound (hg : Scales g r m A L) (he : e.Separated) (hL : 1 ≤ L)
    (hu : (∫⁻ y, accumulated N (I.leftover e n L) y ^ 2 ∂law) ≤ 1)
    {F : ℝ} (hf : (r (3*m+1):ℝ) ≤ F) :
    (∫⁻ y, totalWeight e N y ^ 2 ∂law) ≤ ENNReal.ofReal (budget d m L F) ^ 2 := by
  have h₁ : (∫⁻ y, accumulated N (I.unpaid e n L) y ^ 2 ∂law) ≤
      (1 + ENNReal.ofReal (6*L^2*(F+1)))^2 := by
    refine (I.unpaid_square (u := 1) he hL (by simpa using hu)).trans ?_
    gcongr
  have h₂ : Coarse.moment (cells n N r m) Set.univ (I.detected e.A e.B) 2 ≤
      ENNReal.ofReal (m*(((7+2*d.Q)*F)^2*√d.V.toReal)) ^ 2 := by
    have ht (j : Fin m) : (r (target j):ℝ) ≤ F :=
      (NNReal.coe_le_coe.mpr (hg.mono (by unfold target; omega))).trans hf
    refine (I.detected_moment hg (cells_inTime _ _ _ _) _ _ ht).trans_eq ?_
    have hQ := d.price
    have hF := (r (3*m+1)).coe_nonneg.trans hf
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg m), ENNReal.ofReal_natCast,
      ENNReal.ofReal_mul (sq_nonneg _),mul_pow,mul_pow,← ENNReal.ofReal_pow (sqrt_nonneg _),
      sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal d.finite,
      ENNReal.ofReal_pow (mul_nonneg (by linarith) hF), ← pow_mul]
  refine (totalWeight_square (I.detected_measurable _ _) h₁ h₂).trans_eq ?_
  have hF := (r (3*m+1)).coe_nonneg.trans hf
  rw [budget,ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_one,
    ENNReal.ofReal_mul (by positivity : 0 ≤ (m:ℝ)*(((7+2*d.Q)*F)^2*√d.V.toReal))]

end Grid

end Annulus

end Coordinates

end Response

end
end KPZ
