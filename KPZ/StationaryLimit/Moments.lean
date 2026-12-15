module

public import KPZ.StationaryLimit.Process

@[expose] public section

namespace KPZ.StationaryLimit

open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Equilibrium Calibration Fields Profiles Interpolation
open Response (VarianceRate stationaryLaw NormBound)
noncomputable section

variable {ρ : ProbabilityMeasure Profile} {σ : LineLaw} {V D : ℝ≥0} {m : ℕ}

variable {X Y : ℕ → Profile → ℝ} {z : ℕ → ℝ} {u : ℝ}

def BoundedMoments (ρ : ProbabilityMeasure Profile) (X : ℕ → Profile → ℝ) : Prop :=
  ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ → ∃ C : ℝ, ∀ᶠ m in atTop, NormBound (ρ : Measure Profile) (X m) p C

theorem BoundedMoments.one (ρ : ProbabilityMeasure Profile) :
    BoundedMoments ρ (fun _ _ => 1) := by
  intro p hp _
  refine ⟨1,Eventually.of_forall fun _ => ⟨memLp_const _,?_⟩⟩
  rw [lpNorm_const (zero_lt_one.trans_le hp).ne' (NeZero.ne _),norm_one,
    probReal_univ,one_rpow,mul_one]

theorem BoundedMoments.mul (hx : BoundedMoments ρ X) (hy : BoundedMoments ρ Y) :
    BoundedMoments ρ (fun m w => X m w * Y m w) := by
  intro p hp he
  have h₀ := zero_lt_one.trans_le hp
  have h₁ : 1 ≤ 2*p := one_le_mul_of_one_le_of_one_le (by norm_num) hp
  have h₂ : 2*p ≠ ∞ := ENNReal.mul_ne_top (by norm_num) he
  have hh : ENNReal.HolderTriple (2*p) (2*p) p := by
    constructor
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    simp only [ENNReal.toReal_inv,ENNReal.toReal_mul,ENNReal.toReal_ofNat, mul_inv_rev]
    ring
  obtain ⟨A,ha⟩ := hx _ h₁ h₂
  obtain ⟨B,hb⟩ := hy _ h₁ h₂
  exact ⟨A*B,(ha.and hb).mono fun _ h => h.1.mul h.2⟩

theorem BoundedMoments.pow (hx : BoundedMoments ρ X) (k : ℕ) :
    BoundedMoments ρ (fun m w => X m w ^ k) := by
  induction k with
  | zero => simpa using BoundedMoments.one ρ
  | succ k ih => simpa only [pow_succ] using ih.mul hx

theorem BoundedMoments.prod {ι : Type*} {F : ι → ℕ → Profile → ℝ}
    (h : ∀ i, BoundedMoments ρ (F i)) (s : Finset ι) :
    BoundedMoments ρ (fun m w => ∏ i ∈ s, F i m w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using BoundedMoments.one ρ
  | @insert i s hi ih => simpa only [Finset.prod_insert hi] using (h i).mul ih

theorem moving_bound (hρ : StationarySlopes ρ) (hV : 0 < V) (hv : VarianceRate (stationaryLaw ρ) V)
    (hz : Tendsto z atTop (𝓝 u)) :
    BoundedMoments ρ (fun m w => rescaled m w (z m)) := by
  intro p hp he
  obtain ⟨n,hn,hw,ha⟩ := matching hρ hV hv
  let A := √((V:ℝ)/Drift.standardRate) + 1
  obtain ⟨C,hC,h⟩ := max_bounds hρ (show 1 ≤ |u|+2 by linarith [abs_nonneg u]) hp he
  have ht := hw.mul hz
  rw [one_mul] at ht
  refine ⟨A*C,?_⟩
  filter_upwards [hn.eventually_gt_atTop 0,ha.eventually (gt_mem_nhds
      (show √((V:ℝ)/Drift.standardRate) < A from lt_add_one _)),
    ht.abs.eventually (gt_mem_nhds (lt_add_one _)),
    ((spatialWidth_tendsto beta_growth).comp (tendsto_natCast_atTop_atTop.comp hn)).eventually_ge_atTop 1]
    with m hm ham htm hwm
  change 1 ≤ spatialWidth (n m) at hwm
  have hh := h (n m) hm (n m) (by exact_mod_cast hm) (|u|+1) (by positivity) (by linarith)
  rw [div_self (Calibration.beta_pos _).ne',mul_one] at hh
  have h₀ := div_nonneg (Calibration.beta_pos (n m)).le (sqrt_nonneg (m:ℝ))
  refine ((hh.const_mul h₀).mono (mul_le_mul_of_nonneg_right ham.le hC.le)).mono_ae
    ((ContinuousMap.measurable_eval _).comp (measurable_rescaled m)).aestronglyMeasurable ?_
  filter_upwards with w
  rw [← rescale hm m w,dilation_apply,abs_mul,abs_of_nonneg h₀,abs_of_nonneg
    (mul_nonneg h₀ (maximum_nonneg _ _))]
  exact mul_le_mul_of_nonneg_left (le_maximum _ htm.le) h₀

variable {ι : Type} [Fintype ι]

theorem moving_moments (hρ : StationarySlopes ρ) (hV : 0 < V)
    (hv : VarianceRate (stationaryLaw ρ) V) (hb : Brownian.Law σ V)
    {y : ℕ → ι → ℝ} {x : ι → ℝ} (hy : Tendsto y atTop (𝓝 x)) (p : ι → ℕ) :
    Tendsto (fun m => ∫ w, ∏ i, rescaled m w (y m i) ^ p i ∂(ρ : Measure Profile)) atTop
      (𝓝 (∫ f, ∏ i, f (x i) ^ p i ∂(σ : Measure Line))) := by
  have hm := BoundedMoments.prod
    (fun i => (moving_bound hρ hV hv (tendsto_pi_nhds.mp hy i)).pow (p i)) Finset.univ
  obtain ⟨C,hC⟩ := hm 2 (by norm_num) (by norm_num)
  let F : C((ι → ℝ) × Line, ℝ) := ⟨fun a => ∏ i, a.2 (a.1 i) ^ p i, by fun_prop⟩
  exact weak_mean (moving (law_limit hρ hV hv hb) (rescaled_law ρ) F hy)
    (hC.mono fun _ h => h.square_integral)

theorem moments (hρ : StationarySlopes ρ) (hV : 0 < V) (hv : VarianceRate (stationaryLaw ρ) V)
    (hb : Brownian.Law σ V) (x : ι → ℝ) (p : ι → ℕ) :
    Tendsto (fun m => ∫ w, ∏ i, rescaled m w (x i) ^ p i ∂(ρ : Measure Profile)) atTop
      (𝓝 (∫ f, ∏ i, f (x i) ^ p i ∂(σ : Measure Line))) :=
  moving_moments hρ hV hv hb tendsto_const_nhds p

def mesh (m : ℕ) (x : ℝ) := (⌊(m:ℝ)*x⌋:ℝ)/m

theorem mesh_limit (x : ℝ) : Tendsto (fun m => mesh m x) atTop (𝓝 x) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hp : 0 < (m:ℝ) := by positivity
  rw [Real.dist_eq,mesh,div_sub' hp.ne',abs_div,abs_of_pos hp]
  exact div_le_div_of_nonneg_right (Corner.close (.inl rfl)) hp.le

theorem floor_moments (hρ : StationarySlopes ρ) (hV : 0 < V)
    (hv : VarianceRate (stationaryLaw ρ) V) (hb : Brownian.Law σ V) (x : ι → ℝ) (p : ι → ℕ) :
    Tendsto (fun m : ℕ => ∫ w, ∏ i, (value ⌊m*x i⌋ w / √m) ^ p i ∂(ρ : Measure Profile))
      atTop (𝓝 (∫ f, ∏ i, f (x i) ^ p i ∂(σ : Measure Line))) := by
  refine (moving_moments hρ hV hv hb (y := fun m i => mesh m (x i))
    (tendsto_pi_nhds.mpr fun i => mesh_limit (x i)) p).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  simp only [mesh,grid hm]

end
end KPZ.StationaryLimit
