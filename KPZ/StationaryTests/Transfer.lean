module

public import KPZ.StationaryTests.Rescale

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

variable [Fintype ι]

def cross (σ : LineLaw) (a b : ℝ) (l r θ : ι → ℝ) :=
  ∫ f, phase (∑ i, θ i * Mixing.gap (l i) (r i) f) *
    (Mixing.gap a b f : ℂ) ∂(σ : Measure Line)

def splitError (σ : LineLaw) (l r θ : ι → ℝ) :=
  (∫ f, phase (∑ i, θ i * Mixing.gap (l i) (r i) f) ∂(σ : Measure Line)) -
    ∏ i, ∫ f, phase (θ i * Mixing.gap (l i) (r i) f) ∂(σ : Measure Line)

theorem Matches.weighted_limit (h : Matches m κ) (hρ : StationarySlopes ρ)
    (hl : Converges ρ κ A W σ ν) (a b : ℝ) (l r θ : ι → ℝ) :
    Tendsto (fun j => weighted ρ (m j) a b l r θ) atTop
      (𝓝 ((↑(size σ 1))⁻¹ * cross σ a b l r (fun i => θ i * (size σ 1)⁻¹))) := by
  have ht := h.joint hρ hl (fun i : Option ι => i.elim a l)
    (fun i : Option ι => i.elim b r)
  let F (v : Option ι → ℝ) := phase (∑ i, θ i * v (some i)) * (v none : ℂ)
  have hd := ht.continuous_comp (show Continuous F by unfold F; fun_prop)
  obtain ⟨C,hC⟩ := h.bound hρ hl a b
  have hw := StationaryLimit.weak_complex (C := C) hd (by
    filter_upwards [hC] with j hj
    simpa only [F,Function.comp_apply,norm_mul,Mixing.norm_phase,one_mul,Complex.norm_real,
      Real.norm_eq_abs,Option.elim_none] using hj.abs)
  unfold weighted cross
  simp only [Function.comp_apply,F,Option.elim_none,Option.elim_some,Complex.ofReal_mul,
    Complex.ofReal_inv,← mul_assoc] at hw
  rw [← integral_const_mul]
  convert hw using 4
  ring

theorem Matches.error_limit (h : Matches m κ) (hρ : StationarySlopes ρ)
    (hl : Converges ρ κ A W σ ν) (l r θ : ι → ℝ) :
    Tendsto (fun j => error ρ (m j) l r θ) atTop
      (𝓝 (splitError σ l r (fun i => θ i * (size σ 1)⁻¹))) := by
  have ht := h.joint hρ hl l r
  have hs := StationaryLimit.weak_phase (ht.continuous_comp
    (show Continuous (fun v : ι → ℝ => ∑ i, θ i * v i) by fun_prop))
  have hi (i : ι) := StationaryLimit.weak_phase (ht.continuous_comp
    (show Continuous (fun v : ι → ℝ => θ i * v i) by fun_prop))
  simpa only [Function.comp_apply,← mul_assoc,splitError,error] using
    hs.sub (tendsto_finsetProd Finset.univ (fun i _ => hi i))

theorem MeanTest.limit (h : MeanTest ρ) (hρ : StationarySlopes ρ) (hl : Converges ρ κ A W σ ν)
    [Nonempty ι] {a b : ℚ} (hab : a < b) (l r θ : ι → ℚ) (he : ∀ i, l i ≤ r i ∧ r i < a) :
    cross σ a b (fun i => l i) (fun i => r i) (fun i => θ i * (size σ 1)⁻¹) = 0 := by
  have hm := match_width hl
  have hh := tendsto_nhds_unique
    (hm.weighted_limit hρ hl a b (fun i => l i) (fun i => r i) (fun i => θ i))
    ((h a b hab l r θ he).comp hm.large)
  exact (mul_eq_zero.mp hh).resolve_left (by
    have := (Mixing.regular hρ hl).positive zero_lt_one
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr this.ne'))

theorem SepTest.limit (h : SepTest ρ) (hρ : StationarySlopes ρ) (hl : Converges ρ κ A W σ ν)
    (l r θ : ι → ℚ) (he : ∀ i, l i ≤ r i) (hp : Pairwise fun i j => r i < l j ∨ r j < l i) :
    splitError σ (fun i => l i) (fun i => r i) (fun i => θ i * (size σ 1)⁻¹) = 0 := by
  have hm := match_width hl
  exact tendsto_nhds_unique
    (hm.error_limit hρ hl (fun i => l i) (fun i => r i) (fun i => θ i))
    ((h l r θ he hp).comp hm.large)

theorem BrownianLimits.mean_test (h : BrownianLimits ρ) (hρ : StationarySlopes ρ) :
    MeanTest ρ := by
  intro a b hab ι _ _ l r θ hx
  apply tendsto_of_subseq_tendsto
  intro m hm
  obtain ⟨A,W,σ,ν,κ,φ,_,hl,hs⟩ := match_subsequence hρ hm
  obtain ⟨V,_,hb⟩ := h hl
  have hw := hs.weighted_limit hρ hl a b (fun i => l i) (fun i => r i) (fun i => θ i)
  have he := StationaryLimit.brownian_mean hb (a := a) (b := b) (by exact_mod_cast hab) 1
    (fun i => l i) (fun i => r i) (fun i => θ i * (size σ 1)⁻¹) (fun i => by
      exact_mod_cast And.intro ((hx i).1.trans (hx i).2.le) (hx i).2.le)
  simp only [one_mul] at he
  rw [show cross σ a b (fun i => l i) (fun i => r i) (fun i => θ i * (size σ 1)⁻¹) = 0
    from he,mul_zero] at hw
  exact ⟨φ,hw⟩

theorem BrownianLimits.sep_test (h : BrownianLimits ρ) (hρ : StationarySlopes ρ) :
    SepTest ρ := by
  intro ι _ l r θ hx hp
  apply tendsto_of_subseq_tendsto
  intro m hm
  obtain ⟨A,W,σ,ν,κ,φ,_,hl,hs⟩ := match_subsequence hρ hm
  obtain ⟨V,_,hb⟩ := h hl
  have hw := hs.error_limit hρ hl (fun i => l i) (fun i => r i) (fun i => θ i)
  have he := StationaryLimit.brownian_separated hb 1 (fun i => l i) (fun i => r i)
    (fun i => θ i * (size σ 1)⁻¹) (fun i => by exact_mod_cast hx i)
    (fun i j hne => by exact_mod_cast (hp hne).imp LT.lt.le LT.lt.le) Finset.univ
  simp only [one_mul] at he
  have hz : splitError σ (fun i => l i) (fun i => r i) (fun i => θ i * (size σ 1)⁻¹) = 0 :=
    sub_eq_zero.mpr he
  rw [hz] at hw
  exact ⟨φ,hw⟩

end
end KPZ.StationaryTests
