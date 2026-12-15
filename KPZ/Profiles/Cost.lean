module

public import KPZ.Profiles.Width

@[expose] public section

namespace KPZ.Profiles

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Equilibrium Fields Intervals Response
variable {ρ : ProbabilityMeasure Profile} {s t : ℝ≥0} {m n k : ℕ}
  {x y j : ℤ} {a b c₀ C A D R L p q η ε δ u v : ℝ}

open Interpolation Set
open KPZDirectedLandscape KPZDirectedLandscape.FieldProbability
variable {α d h l r u₁ u₂ : ℝ} {i : ℤ} {p₀ : ℝ≥0∞} {κ : ℕ → ℕ} {ν : FieldLaw}

open scoped Intrinsic
variable {σ : LineLaw} {A₀ W₀ : Curve} {τ : Time}

open Comparison.Endpoint Comparison.Shape
variable {f : Line} {z z₁ z₂ : ℝ}

theorem half_cone : Cone (1/2) := ⟨by norm_num,by norm_num⟩

/-- The linear continuation agrees with the rescaled deterministic loss on
each compact interval for all large times. -/
def cost (n : ℕ) : Line :=
  ⟨fun z => n / beta n * continued (1/2) (angularWidth n * z),
    continuous_const.mul ((continuousOn_univ.mp (half_cone.convex.continuousOn
      isOpen_univ)).comp (continuous_const.mul continuous_id))⟩

theorem cost_nonneg (n : ℕ) (z : ℝ) : 0 ≤ cost n z :=
  mul_nonneg (div_nonneg (Nat.cast_nonneg _) (beta_pos _).le) (half_cone.nonneg _)

@[simp]
theorem cost_zero (n : ℕ) : cost n 0 = 0 := by
  simp only [cost,ContinuousMap.coe_mk,mul_zero,half_cone.zero]

theorem cost_abs (n : ℕ) (z : ℝ) : cost n |z| = cost n z := by
  unfold cost
  simp only [ContinuousMap.coe_mk]
  rw [← continued_abs _ (_*|z|),← continued_abs _ (_*z),abs_mul,abs_mul,abs_abs]

theorem cost_convex (n : ℕ) : ConvexOn ℝ univ (cost n) := by
  let g : ℝ →ₗ[ℝ] ℝ := angularWidth n • LinearMap.id
  exact (half_cone.convex.comp_linearMap g).smul (div_nonneg
    (Nat.cast_nonneg n) (beta_pos n).le)

theorem cost_equal (L : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ z : ℝ, |z| ≤ L →
      cost n z = n * loss (angularWidth n * z) / beta n := by
  filter_upwards [eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (estimates.window.angle_small L (half_pos zero_lt_one))]
    with n hn h z hz
  have hu := angularWidth_pos (Nat.cast_pos.mpr hn)
  have hv : |angularWidth n*z| ≤ 1/2 := by
    rw [abs_mul,abs_of_pos hu,mul_comm]
    exact (mul_le_mul_of_nonneg_right hz hu.le).trans h
  simp only [cost,ContinuousMap.coe_mk,inside hv,div_mul_eq_mul_div]

theorem cost_unit : ∀ᶠ n : ℕ in atTop, cost n 1 = 1 := by
  have h₁ := angular_contraction.loss_pos zero_lt_one le_rfl
  filter_upwards [eventually_gt_atTop 0,cost_equal 1,
    tendsto_natCast_atTop_atTop.eventually (beta_div_tendsto.eventually_lt_const h₁)]
    with n hn he h
  have hl := angularWidth_loss (Nat.cast_pos.mpr hn) h.le
  rw [NNReal.coe_natCast] at hl
  rw [he _ (by simp),mul_one,hl,div_self (beta_pos _).ne']

theorem cost_upper (hL : 0 < L) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n : ℕ in atTop, ∀ z : ℝ, |z| ≤ L → cost n z ≤ D := by
  obtain ⟨D,hD,h⟩ := estimates.window.loss_multiple hL
  refine ⟨D,hD,?_⟩
  filter_upwards [eventually_gt_atTop 0,cost_equal L,tendsto_natCast_atTop_atTop.eventually h]
    with n hn he h z hz
  have hw := angularWidth_pos (Nat.cast_pos.mpr hn)
  have h₁ : |angularWidth n*z| ≤ |angularWidth n*L| := by
    rw [abs_mul,abs_mul,abs_of_pos hL]
    gcongr
  have h₂ := half_cone.monotone h₁
  have h₃ : cost n z ≤ cost n L :=
    mul_le_mul_of_nonneg_left h₂ (div_nonneg (Nat.cast_nonneg _) (beta_pos _).le)
  apply h₃.trans
  rw [he _ (abs_of_pos hL).le,mul_comm (angularWidth n),div_le_iff₀ (beta_pos _)]
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  change loss (L * angularWidth n) ≤ D*(beta n / ((n:ℝ≥0):ℝ)) at h
  rw [NNReal.coe_natCast,← mul_div_assoc,le_div_iff₀ hn'] at h
  exact le_trans (by rw [mul_comm]) h

theorem cost_slope {n : ℕ} (hC : 0 ≤ C) (hz : |z₁| ≤ |z₂|) (hd : |z₂-z₁| ≤ 1)
    (hc : cost n (|z₁|+1) ≤ C) :
    |cost n z₂-cost n z₁| ≤ C*|z₂-z₁| := by
  have he : |angularWidth n*z₁| ≤ |angularWidth n*z₂| := by
    rw [abs_mul,abs_mul]
    gcongr
  have hm : cost n z₁ ≤ cost n z₂ := mul_le_mul_of_nonneg_left (half_cone.monotone he)
    (div_nonneg (Nat.cast_nonneg _) (beta_pos _).le)
  rw [abs_of_nonneg (sub_nonneg.mpr hm),← cost_abs _ z₁,← cost_abs _ z₂]
  rcases hz.eq_or_lt with h|h
  · rw [h,sub_self]
    exact mul_nonneg hC (abs_nonneg _)
  have h' := (le_abs_self _).trans (abs_abs_sub_abs_le z₂ z₁)
  have hu := (cost_convex n).secant_mono (mem_univ |z₁|) (mem_univ |z₂|)
    (mem_univ (|z₁|+1)) h.ne' (by linarith) (by linarith)
  rw [add_sub_cancel_left,div_one,div_le_iff₀ (sub_pos.mpr h)] at hu
  exact hu.trans (mul_le_mul (by linarith [cost_nonneg n |z₁|]) h' (sub_nonneg.mpr hz) hC)

theorem cost_bounds : LocalBounds cost := by
  intro z
  obtain ⟨D,hD,h⟩ := cost_upper (show 0 < |z|+2 by positivity)
  refine ⟨1,D,zero_lt_one,hD,?_⟩
  filter_upwards [h] with n hn
  rw [abs_of_nonneg (cost_nonneg _ _)]
  refine ⟨hn z (by linarith),fun y hy => ?_⟩
  rw [Real.dist_eq] at hy
  rw [Real.dist_eq,Real.dist_eq]
  rcases le_total |z| |y| with hz|hz
  · exact cost_slope hD.le hz hy.le (hn _ (by rw [abs_of_nonneg (by positivity)]; linarith))
  rw [abs_sub_comm,abs_sub_comm y]
  exact cost_slope hD.le hz (by rw [abs_sub_comm]; exact hy.le)
    (hn _ (by rw [abs_of_nonneg (by positivity)];linarith))

def CostLimit (κ : ℕ → ℕ) (f : Line) := Tendsto (fun j => cost (κ j)) atTop (𝓝 f)

theorem CostLimit.value (hd : CostLimit κ f) (hk : Tendsto κ atTop atTop) (z : ℝ) :
    Tendsto (fun j => κ j * loss (angularWidth (κ j)*z) / beta (κ j)) atTop (𝓝 (f z)) := by
  have h := ((continuous_eval_const z).tendsto _).comp hd
  exact h.congr' ((hk.eventually (cost_equal |z|)).mono fun _ h => h _ le_rfl)

theorem cost_subsequence (hl : Converges ρ κ A₀ W₀ σ ν) :
    ∃ (f : Line) (φ : ℕ → ℕ), StrictMono φ ∧ Converges ρ (κ ∘ φ) A₀ W₀ σ ν ∧
      CostLimit (κ ∘ φ) f := by
  obtain ⟨f,φ,hφ,h⟩ := cost_bounds.subseq κ
  have ht := hφ.tendsto_atTop
  exact ⟨f,φ,hφ,⟨hl.large.comp ht,hl.height.comp ht,hl.space.comp ht,
    hl.profile.comp ht,hl.kernel.comp ht⟩,h⟩

end
end KPZ.Profiles
