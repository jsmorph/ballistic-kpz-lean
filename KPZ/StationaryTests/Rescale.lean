module

public import KPZ.StationaryTests.Basic

@[expose] public section

namespace KPZ.StationaryTests

open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Equilibrium Profiles Calibration Interpolation KPZDirectedLandscape
open Mixing (phase size)
open StationaryLimit (interval)
open Response (NormBound)
open scoped Intrinsic
noncomputable section

variable {ρ : ProbabilityMeasure Profile} {σ : LineLaw} {m κ : ℕ → ℕ}
  {A W : Curve} {ν : FieldLaw} {ι : Type} {a b d : ℝ} {V : ℝ≥0}

structure Matches (m κ : ℕ → ℕ) : Prop where
  large : Tendsto m atTop atTop
  width : Tendsto (fun j => (m j:ℝ) / spatialWidth (κ j)) atTop (𝓝 1)

theorem Matches.comp (h : Matches m κ) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Matches (m ∘ φ) (κ ∘ φ) := ⟨h.large.comp hφ,h.width.comp hφ⟩

theorem match_width (hl : Converges ρ κ A W σ ν) :
    Matches (fun j => ⌊spatialWidth (κ j)⌋₊) κ :=
  ⟨tendsto_nat_floor_atTop.comp hl.width_large,tendsto_nat_floor_div_atTop.comp hl.width_large⟩

theorem match_length (hm : Tendsto m atTop atTop) :
    ∃ κ, Tendsto κ atTop atTop ∧ Matches m κ := by
  choose t ht hw using fun j => Mixing.time_of_width (le_max_left (1:ℝ) (m j:ℝ))
  have hs : Tendsto (fun j => (t j:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun j => (le_max_right _ _).trans ((hw j).symm.trans_le (spatialWidth_le _)))
      (tendsto_natCast_atTop_atTop.comp hm)
  let k := fun j => ⌈(t j:ℝ)⌉₊
  have hu : Tendsto (fun j => (t j:ℝ) / k j) atTop (𝓝 1) := by
    simpa only [Function.comp_def,inv_div,inv_one] using (tendsto_nat_ceil_div_atTop.comp hs).inv₀
      one_ne_zero
  have h (j : ℕ) : t j ≤ (k j:ℝ≥0) :=
    NNReal.coe_le_coe.mp (by rw [NNReal.coe_natCast]; exact Nat.le_ceil _)
  refine ⟨k,tendsto_nat_ceil_atTop.comp hs,hm,?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hu tendsto_const_nhds
  · filter_upwards [hm.eventually_ge_atTop 1] with j hj
    simpa only [hw,NNReal.coe_natCast,max_eq_right (show (1:ℝ) ≤ m j by exact_mod_cast hj)] using
      (spatialWidth_ratio (zero_lt_one.trans_le (ht j)) (h j)).1
  filter_upwards with j
  have hp := zero_lt_one.trans_le (ht j)
  apply (div_le_one (spatialWidth_pos (hp.trans_le (h j)))).mpr
  exact (le_max_right _ _).trans ((hw j).symm.trans_le (spatialWidth_mono hp (h j)))

theorem match_subsequence (hρ : StationarySlopes ρ) (hm : Tendsto m atTop atTop) :
    ∃ (A W : Curve) (σ : LineLaw) (ν : FieldLaw) (κ φ : ℕ → ℕ),
      StrictMono φ ∧ Converges ρ κ A W σ ν ∧ Matches (m ∘ φ) κ := by
  obtain ⟨n,hn,hh⟩ := match_length hm
  obtain ⟨A,W,σ,ν,φ,hφ,hl⟩ := Profiles.subsequence hρ hn
  exact ⟨A,W,σ,ν,n ∘ φ,φ,hφ,hl,hh.comp hφ.tendsto_atTop⟩

def site (m k : ℕ) (x : ℝ) := (⌊m*x⌋:ℝ) / spatialWidth k

theorem Matches.site (h : Matches m κ) (x : ℝ) :
    Tendsto (fun j => StationaryTests.site (m j) (κ j) x) atTop (𝓝 x) := by
  have ht := ((StationaryLimit.mesh_limit x).comp h.large).mul h.width
  rw [mul_one] at ht
  refine ht.congr' ?_
  filter_upwards [h.large.eventually_gt_atTop 0] with j hj
  simp only [Function.comp_apply,StationaryLimit.mesh,StationaryTests.site]
  rw [← mul_div_assoc,div_mul_cancel₀ _ (by positivity : (m j:ℝ) ≠ 0)]

theorem Matches.normalization (h : Matches m κ) (hρ : StationarySlopes ρ)
    (hl : Converges ρ κ A W σ ν) :
    Tendsto (fun j => c ρ (m j) / beta (κ j)) atTop (𝓝 (size σ 1)) := by
  refine (Profiles.mean_abs hρ hl h.width).congr' ?_
  filter_upwards [hl.positive] with j hj using Profiles.mean_grid ρ hj (m j)

theorem Matches.coefficient (h : Matches m κ) (hρ : StationarySlopes ρ)
    (hl : Converges ρ κ A W σ ν) :
    Tendsto (fun j => beta (κ j) / c ρ (m j)) atTop (𝓝 (size σ 1)⁻¹) := by
  simpa only [inv_div] using (h.normalization hρ hl).inv₀
    ((Mixing.regular hρ hl).positive zero_lt_one).ne'

theorem interval_eq {n : ℕ} (hn : 0 < n) (ρ : ProbabilityMeasure Profile) (m : ℕ)
    (a b : ℝ) (w : Profile) :
    interval ρ m a b w = (beta n / c ρ m) *
      (scaled n w (site m n b) - scaled n w (site m n a)) := by
  rw [interval,site,site,scaled_grid hn,scaled_grid hn,← sub_div]
  have ha := Calibration.beta_pos n
  field_simp

theorem Matches.bound (h : Matches m κ) (hρ : StationarySlopes ρ)
    (hl : Converges ρ κ A W σ ν) (a b : ℝ) :
    ∃ C : ℝ, ∀ᶠ j in atTop,
      NormBound (ρ : Measure Profile) (interval ρ (m j) a b) 2 C := by
  obtain ⟨C,_,hc⟩ := Profiles.moving_bound hρ hl (h.site a) (p₀ := 2) (by norm_num) (by norm_num)
  obtain ⟨D,_,hd⟩ := Profiles.moving_bound hρ hl (h.site b) (p₀ := 2) (by norm_num) (by norm_num)
  refine ⟨((size σ 1)⁻¹+1)*(D+C),?_⟩
  filter_upwards [hl.positive,hc,hd,(h.coefficient hρ hl).eventually
    (gt_mem_nhds (lt_add_one _))] with j hj hc hd ht
  have hh := hd.sub hc (by norm_num)
  have h₀ := div_nonneg (Calibration.beta_pos (κ j)).le (c_nonneg ρ (m j))
  refine ((hh.const_mul h₀).mono (mul_le_mul_of_nonneg_right ht.le hh.nonneg)).congr ?_
  exact ae_of_all _ fun w => (interval_eq hj ρ _ _ _ w).symm

theorem Matches.joint [Fintype ι] (h : Matches m κ) (hρ : StationarySlopes ρ)
    (hl : Converges ρ κ A W σ ν) (l r : ι → ℝ) :
    TendstoInDistribution (fun j w i => interval ρ (m j) (l i) (r i) w) atTop
      (fun f i => (size σ 1)⁻¹ * Mixing.gap (l i) (r i) f)
      (fun _ => (ρ : Measure Profile)) (σ : Measure Line) := by
  let F : C((ℝ × (ι → ℝ) × (ι → ℝ)) × Line,ι → ℝ) :=
    ⟨fun p i => p.1.1 * (p.2 (p.1.2.2 i) - p.2 (p.1.2.1 i)),by fun_prop⟩
  have he (x : ι → ℝ) : Tendsto (fun j i => StationaryTests.site (m j) (κ j) (x i)) atTop (𝓝 x) :=
    tendsto_pi_nhds.mpr fun i => h.site _
  have ht := moving hl.profile (fun _ => scaled_law ρ _) F
    ((h.coefficient hρ hl).prodMk_nhds ((he l).prodMk_nhds (he r)))
  refine ⟨fun j => (show Measurable (fun w i => interval ρ (m j) (l i) (r i) w)
      by unfold interval; fun_prop).aemeasurable,ht.aemeasurable_limit,ht.tendsto.congr' ?_⟩
  filter_upwards [hl.positive] with j hj
  apply ProbabilityMeasure.toMeasure_injective
  exact Measure.map_congr (ae_of_all _ fun w => funext fun i => (interval_eq hj ρ _ _ _ w).symm)

end
end KPZ.StationaryTests
