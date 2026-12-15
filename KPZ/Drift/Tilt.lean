module

public import KPZ.Drift.Cut

@[expose] public section

namespace KPZ.Drift

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Equilibrium Profiles Comparison.Endpoint Set KPZDirectedLandscape
open scoped Intrinsic

variable {ρ : ProbabilityMeasure Profile} {κ : ℕ → ℕ}
  {ν : FieldLaw} {σ : LineLaw} {A₀ W₀ : Curve} {τ : Time} {f g d : Line}
  {a b c C D K L M p q r u x y z δ ε η : ℝ} {A T : ℝ≥0} {w : Pair}

open ProbabilityTheory
variable {V : ℝ≥0}
variable {j : ℝ → ℝ} {n m : ℕ}

namespace Parabola

def normal (b : ℝ) (w : Pair) := (√b)⁻¹*gap (-b) b w.1

def parameter (V : ℝ≥0) (b p : ℝ) := p*√b/V

theorem normal_law (h : Brownian.Law σ V) (hb : 0 < b) (ν : FieldLaw) :
    MeasurePreserving (normal b) (σ.prod ν : Measure Pair) (gaussianReal 0 (2*V)) := by
  have h₁ : -b ≤ b := by linarith
  have hx := gap_law h h₁
  have hh : MeasurePreserving (fun x : ℝ => (√b)⁻¹*x)
      (gaussianReal 0 (V*(b- -b).toNNReal)) (gaussianReal 0 (2*V)) := by
    refine ⟨by fun_prop,?_⟩
    rw [gaussianReal_map_const_mul,mul_zero]
    congr 1
    apply NNReal.eq
    simp only [NNReal.coe_mul,NNReal.coe_mk,NNReal.coe_ofNat,coe_toNNReal _ (sub_nonneg.mpr h₁)]
    rw [inv_pow,sq_sqrt hb.le]
    field_simp
    ring
  rw [ProbabilityMeasure.toMeasure_prod]
  exact hh.comp (hx.comp measurePreserving_fst)

theorem tilted (h : Brownian.Law σ V) (hV : 0 < V) (τ : Time)
    (hb : 0 < b) (p : ℝ) (ν : FieldLaw) :
    Response.tiltedMean (σ.prod ν : Measure Pair) (gain τ 0 0) (normal b) (parameter V b p) =
      exp (p^2*b/V) * cutMean σ ν τ b p := by
  have hv := NNReal.coe_pos.mpr hV
  have hs := sqrt_pos.mpr hb
  have he := cameron_integral h hV (by linarith : -b < b) p ν
    (measurable_gain τ 0 0)
  simp only [gain_add,add_zero] at he
  rw [Response.tiltedMean,cutMean,clip,he,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with w
  rw [density,← mul_assoc,← exp_add,mul_comm]
  congr 2
  rw [normal,parameter]
  field_simp
  ring

def tiltedPair (σ : LineLaw) (ν : FieldLaw) (V : ℝ≥0) (τ : Time) (b p : ℝ) :=
  exp (p^2*b/V) * (cutMean σ ν τ b p + cutMean σ ν τ b (-p))

def coeff (σ : LineLaw) (ν : FieldLaw) (τ : Time) (b : ℝ) :=
  covariance (gain τ 0 0) (normal b ^ 2) (σ.prod ν : Measure Pair)

theorem tilt_bound (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν)
    (h : Brownian.Law σ V) (hV : 0 < V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : Time, τ.val ≤ 1 → ∀ b : ℝ, 0 < b →
      ∀ p : ℝ, 0 ≤ parameter V b p → parameter V b p ≤ 1 →
      |tiltedPair σ ν V τ b p - (parameter V b p)^2*coeff σ ν τ b| ≤
        C*A₀ τ*(parameter V b p)^3 := by
  obtain ⟨D,hD,hg⟩ := norms hρ hl 1 1 (q := 2) (by norm_num) (by norm_num)
  let L := lpNorm Response.expMajorant 2 (gaussianReal 0 (2*V))
  have hL : 0 ≤ L := lpNorm_nonneg
  refine ⟨D*L,mul_nonneg (zero_le_one.trans hD) hL,fun τ ht b hb p hp hp' => ?_⟩
  obtain ⟨_,_,_,_,_,he⟩ := hg τ ht 0
  have he' := he 0 (LipschitzWith.const 0 |>.weaken (by norm_num))
  have hh := Response.tiltedMean_error he'.finite (zero_mean hρ hl τ)
    (normal_law h hb ν) hp hp'
  have hn : -parameter V b p = parameter V b (-p) := by simp [parameter,neg_div]
  rw [hn,tilted h hV τ hb,tilted h hV τ hb,neg_sq,← mul_add] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_right he'.bound
    (mul_nonneg (pow_nonneg hp 3) hL)).trans_eq (by ring))

end Parabola

end
end KPZ.Drift
