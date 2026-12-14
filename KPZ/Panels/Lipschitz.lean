module

public import KPZ.Panels.Signs

@[expose] public section

namespace KPZ.Panels

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

variable {k : ℕ} {M x y : ℝ}

theorem ramp_identity (h : x ≤ y) (a : ℝ) : min y a-min x a = max (min y a-x) 0 := by
  rcases le_total a x with ha|ha
  · rw [min_eq_right ha,min_eq_right (ha.trans h),sub_self,max_eq_right (sub_nonpos.mpr ha)]
  rw [min_eq_left ha,max_eq_left (sub_nonneg.mpr (le_min h ha))]

theorem ramp_mono (h : x ≤ y) : Monotone (fun a => min y a-min x a) := by
  intro a b hab
  dsimp only
  rw [ramp_identity h,ramp_identity h]
  exact max_le_max (sub_le_sub_right (min_le_min le_rfl hab) _) le_rfl

theorem weighted_change (σ : Signs k) {f g : ℕ → ℝ}
    (hm : Monotone (fun i => f i-g i)) :
    |weighted σ f-weighted σ g| ≤ (f k-g k)-(f 0-g 0) := by
  simp only [weighted,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [← Finset.sum_range_sub (fun i => f i-g i) k]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_sub,sub_sub_sub_comm,abs_mul,sign_abs,one_mul]
  exact (abs_of_nonneg (sub_nonneg.mpr (hm (Nat.le_succ i)))).le

theorem shear_change (T : ℕ) (σ : Signs k) (hm : 0 ≤ M) (h : x ≤ y) :
    |shearing T M σ y-shearing T M σ x| ≤ M*(y-x) := by
  rw [shearing,shearing,← mul_sub,abs_mul,abs_of_nonneg hm]
  apply mul_le_mul_of_nonneg_left _ hm
  have hd : Monotone (fun i : ℕ => (↑(i*T):ℝ)) :=
    fun _ _ hi => Nat.cast_le.mpr (Nat.mul_le_mul_right _ hi)
  apply (weighted_change σ ((ramp_mono h).comp hd)).trans
  simp only [ramp_identity h]
  exact (sub_le_self _ (le_max_right _ _)).trans
    (max_le (sub_le_sub_right (min_le_left _ _) _) (sub_nonneg.mpr h))

theorem shear_abs (T : ℕ) (σ : Signs k) (hm : 0 ≤ M) (x y : ℝ) :
    |shearing T M σ y-shearing T M σ x| ≤ M*|y-x| := by
  rcases le_total x y with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact shear_change _ _ hm h
  rw [abs_sub_comm,abs_sub_comm y,abs_of_nonneg (sub_nonneg.mpr h)]
  exact shear_change _ _ hm h

theorem shear_lipschitz (T : ℕ) (hm : 0 ≤ M) (σ : Signs k) :
    LipschitzWith ⟨M,hm⟩ (shearing T M σ) :=
  LipschitzWith.of_dist_le_mul (fun x y => by
    rw [Real.dist_eq,Real.dist_eq]
    exact shear_abs T σ hm y x)

end
end KPZ.Panels
