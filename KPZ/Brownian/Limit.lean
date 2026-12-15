module

public import KPZ.Brownian.Prices
public import KPZ.Profiles.Mean
public import KPZ.Response.WeakCovariance
public import KPZ.Response.IncrementBounds

@[expose] public section

namespace KPZ.Brownian

open MeasureTheory ProbabilityTheory Filter Topology Real
open Profiles
open scoped NNReal ENNReal
noncomputable section

open KPZDirectedLandscape KPZDirectedLandscape.FieldProbability Equilibrium
open scoped Intrinsic

variable {ρ : ProbabilityMeasure Profile} {κ : ℕ → ℕ} {A W : Curve} {σ : LineLaw}
    {ν : FieldLaw} {ι : Type} [Fintype ι] [Nonempty ι] {a b : ℝ}

def product (s : ℝ) (v x : ι → ℝ) (a b : ℝ) (f : Line) :=
  max s (highest v (earlier a x f)) * (f b - f a)

private def testMap (s : ℝ) (v : ι → ℝ) : C((ℝ × ℝ × (ι → ℝ)) × Line, ℝ) :=
  ⟨fun p => product s v p.1.2.2 p.1.1 p.1.2.1 p.2, by
    unfold product earlier
    fun_prop⟩

def discrete (s : ℝ) (v x : ι → ℝ) (a b : ℝ) (n : ℕ) (w : Profile) :=
  product s v (Profiles.point n ∘ x) (Profiles.point n a) (Profiles.point n b) (scaled n w)

private theorem distribution (hl : Converges ρ κ A W σ ν)
    (s : ℝ) (v x : ι → ℝ) (a b : ℝ) :
    TendstoInDistribution (fun j => discrete s v x a b (κ j)) atTop (product s v x a b)
      (fun _ => (ρ : Measure Profile)) (σ : Measure Line) := by
  have hx : Tendsto (fun j => Profiles.point (κ j) ∘ x) atTop (𝓝 x) :=
    tendsto_pi_nhds.mpr (fun i => hl.point (x i))
  have ht := moving hl.profile (fun j => scaled_law ρ (κ j)) (testMap s v)
    ((hl.point a).prodMk_nhds ((hl.point b).prodMk_nhds hx))
  unfold discrete
  simpa only [testMap, ContinuousMap.coe_mk] using ht

private theorem product_bound {R s : ℝ} {v x : ι → ℝ}
    (hs : |s| ≤ R) (hv : ∀ i, |v i| ≤ R) (hx : ∀ i, |x i| ≤ R)
    (ha : |a| ≤ R) (hb : |b| ≤ R) (f : Line) :
    |product s v x a b f| ≤ 8 * maximum R f ^ 2 + 2 * R^2 := by
  have hm := maximum_nonneg R f
  have hr := (abs_nonneg _).trans hs
  have hu : |highest v (earlier a x f)| ≤ 2 * maximum R f + R := by
    obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i => earlier a x f i - v i)
    unfold highest
    rw [hi]
    exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
      (by rw [two_mul]; exact add_le_add (le_maximum f (hx i)) (le_maximum f ha))) (hv i))
  have ht : |max s (highest v (earlier a x f))| ≤ 2 * maximum R f + R := by
    rcases le_total s (highest v (earlier a x f)) with h|h
    · rwa [max_eq_right h]
    · rw [max_eq_left h]
      linarith
  have hd : |f b - f a| ≤ 2 * maximum R f + R :=
    (abs_sub _ _).trans (by linarith [le_maximum f ha,le_maximum f hb])
  unfold product
  rw [abs_mul]
  exact (mul_le_mul ht hd (abs_nonneg _) (by positivity)).trans
    (by nlinarith [sq_nonneg (2 * maximum R f - R)])

theorem product_limit (hρ : StationarySlopes ρ) (hl : Converges ρ κ A W σ ν)
    (s : ℝ) (v x : ι → ℝ) (a b : ℝ) :
    Integrable (product s v x a b) (σ : Measure Line) ∧
    Tendsto (fun j => ∫ w, discrete s v x a b (κ j) w ∂(ρ : Measure Profile)) atTop
      (𝓝 (∫ f, product s v x a b f ∂(σ : Measure Line))) := by
  obtain ⟨D,hD⟩ := Finite.bddAbove_range (fun i => max |v i| |x i|)
  let R := max D (max |s| (max |a| |b|)) + 1
  have hR : 0 ≤ R := by unfold R; positivity
  have h₀ : max |s| (max |a| |b|) < R :=
    lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one
  have h₁ (i) : max |v i| |x i| < R := lt_add_of_le_of_pos
    ((hD (Set.mem_range_self i)).trans (le_max_left _ _)) zero_lt_one
  have h₂ (y : ℝ) (h : |y| < R) : ∀ᶠ j in atTop, |Profiles.point (κ j) y| ≤ R :=
    ((hl.point y).abs.eventually (gt_mem_nhds h)).mono fun _ h' => h'.le
  have hx : ∀ᶠ j in atTop, ∀ i, |Profiles.point (κ j) (x i)| ≤ R :=
    eventually_all.mpr (fun i => h₂ _ (max_lt_iff.mp (h₁ i)).2)
  simp only [max_lt_iff] at h₀ h₁
  obtain ⟨C,_,h⟩ := max_bounds hρ (show 1 ≤ R+1 by linarith)
    (by norm_num : (1:ℝ≥0∞) ≤ 4) (by norm_num)
  have ht := distribution hl s v x a b
  have hu : ∀ᶠ j in atTop, Response.NormBound (ρ : Measure Profile)
      (discrete s v x a b (κ j)) 2 (8*C^2 + 2*R^2) := by
    filter_upwards [hl.positive,hl.width_large.eventually_ge_atTop 1,hx,
      h₂ a h₀.2.1,h₂ b h₀.2.2] with j hj hw hx ha hb
    have hm := h (κ j) hj (κ j) (by exact_mod_cast hj) R hR (by nlinarith)
    rw [div_self (Calibration.beta_pos _).ne', mul_one] at hm
    have hd := (hm.sq.const_mul (by norm_num : (0:ℝ) ≤ 8)).add
      (Response.NormBound.const (ρ : Measure Profile) (show 0 ≤ 2*R^2 by positivity))
      (by norm_num)
    apply hd.mono_ae (ht.forall_aemeasurable _).aestronglyMeasurable
    exact ae_of_all _ fun w => (product_bound h₀.1.le (fun i => (h₁ i).1.le)
      (x := Profiles.point (κ j) ∘ x) hx ha hb _).trans (le_abs_self _)
  have hb := hu.mono fun _ hj => hj.square_integral
  exact ⟨((memLp_two_iff_integrable_sq ht.aemeasurable_limit.aestronglyMeasurable).mpr
    (weak_second_moment ht hb).1).integrable (by norm_num), weak_mean ht hb⟩

end
end KPZ.Brownian
