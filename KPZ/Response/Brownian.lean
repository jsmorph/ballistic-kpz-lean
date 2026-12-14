module

public import KPZ.Response.GaussianTilt
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open ProbabilityTheory
open scoped ENNReal

abbrev Line := ℚ → ℝ

/-- The rational coordinates of two-sided Brownian motion with variance rate D. -/
structure Brownian {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (B : Ω → Line)
    (D : ℝ≥0) : Prop where
  measurable : Measurable B
  gaussian : IsGaussianProcess (fun x : ℚ => fun ω => B ω x) μ
  centered : ∀ x, (∫ ω, B ω x ∂μ) = 0
  cov : ∀ x y : ℚ, covariance (fun ω => B ω x) (fun ω => B ω y) μ =
    (D:ℝ) / 2 * (|(x:ℝ)| + |(y:ℝ)| - |(x:ℝ)-y|)

def clipPosition (k : ℕ) (x : ℚ) := (|(x:ℝ)+(k:ℝ)^2| - |(x:ℝ)-(k:ℝ)^2|)/2

theorem clipPosition_eq {k : ℕ} {x : ℚ} (h : |(x:ℝ)| ≤ (k:ℝ)^2) :
    clipPosition k x = (x:ℝ) := by
  rw [abs_le] at h
  rw [clipPosition,abs_of_nonneg (by linarith : 0 ≤ (x:ℝ)+(k:ℝ)^2),
    abs_of_nonpos (by linarith : (x:ℝ)-(k:ℝ)^2 ≤ 0)]
  ring

theorem clipPosition_bound (k : ℕ) (x : ℚ) : |clipPosition k x| ≤ |(x:ℝ)| := by
  let L := (k:ℝ)^2
  have h := abs_abs_sub_abs_le_abs_sub ((x:ℝ)+L) (L-x)
  rw [abs_sub_comm L,show (x:ℝ)+L-(L-x) = 2*x by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    at h
  rw [clipPosition,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),div_le_iff₀ (by norm_num),mul_comm]
  exact h

def continuumGap (k : ℕ) (b : Line) := b ((k:ℚ)^2) - b (-((k:ℚ)^2))

def normalGap (k : ℕ) (b : Line) := (k:ℝ)⁻¹ * continuumGap k b

def bridge (k : ℕ) (b : Line) (x : ℚ) := b x - clipPosition k x / (2*k) * normalGap k b

@[fun_prop] theorem measurable_continuumGap (k : ℕ) : Measurable (continuumGap k) :=
  (measurable_pi_apply _).sub (measurable_pi_apply _)

@[fun_prop] theorem measurable_normalGap (k : ℕ) : Measurable (normalGap k) :=
  measurable_const.mul (measurable_continuumGap k)

@[fun_prop] theorem measurable_bridge (k : ℕ) : Measurable (bridge k) :=
  measurable_pi_iff.mpr fun x => (measurable_pi_apply x).sub
    (measurable_const.mul (measurable_normalGap k))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {B : Ω → Line} {D : ℝ≥0} {k : ℕ}

theorem Brownian.finite (h : Brownian μ B D) (x : ℚ) :
    MemLp (fun ω => B ω x) 2 μ := (h.gaussian.hasGaussianLaw_eval x).memLp (by norm_num)

theorem Brownian.gap_gaussian (h : Brownian μ B D) (k : ℕ) :
    HasGaussianLaw (continuumGap k ∘ B) μ :=
  h.gaussian.hasGaussianLaw_fun_sub (s := (k:ℚ)^2) (t := -((k:ℚ)^2))

theorem Brownian.gap_cov (h : Brownian μ B D) (k : ℕ) (x : ℚ) :
    covariance (fun ω => B ω x) (continuumGap k ∘ B) μ = (D:ℝ) * clipPosition k x := by
  have := h.gaussian.isProbabilityMeasure
  change covariance _ ((fun ω => B ω ((k:ℚ)^2)) - fun ω => B ω (-((k:ℚ)^2))) _ = _
  rw [covariance_sub_right (h.finite x) (h.finite _) (h.finite _),h.cov,h.cov,clipPosition]
  push_cast
  rw [abs_neg,sub_neg_eq_add]
  ring

theorem Brownian.gap_law (h : Brownian μ B D) (k : ℕ) :
    MeasurePreserving (continuumGap k ∘ B) μ (gaussianReal 0 ((k:ℝ≥0)^2 * (2*D))) := by
  have := h.gaussian.isProbabilityMeasure
  refine ⟨(measurable_continuumGap k).comp h.measurable,?_⟩
  have hm : (∫ x, continuumGap k (B x) ∂μ) = 0 := by
    unfold continuumGap
    rw [integral_sub (h.gaussian.hasGaussianLaw_eval _).integrable
      (h.gaussian.hasGaussianLaw_eval _).integrable,h.centered,h.centered,sub_zero]
  have hv : variance (continuumGap k ∘ B) μ = (k:ℝ)^2 * (2*D) := by
    rw [← covariance_self (h.gap_gaussian k).aemeasurable]
    let x := (k:ℚ)^2
    have hp : |(x:ℝ)| ≤ (k:ℝ)^2 := by simp [x]
    have hn : |((-x:ℚ):ℝ)| ≤ (k:ℝ)^2 := by simpa only [Rat.cast_neg,abs_neg] using hp
    have hg := (h.gap_gaussian k).memLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    apply (covariance_sub_left (h.finite x) (h.finite (-x)) hg).trans
    rw [h.gap_cov,h.gap_cov,clipPosition_eq hp,clipPosition_eq hn]
    unfold x
    push_cast
    ring
  rw [(h.gap_gaussian k).map_eq_gaussianReal,hv]
  simp only [Function.comp_apply,hm]
  congr 1
  apply NNReal.eq
  rw [Real.coe_toNNReal _ (by positivity)]
  simp

theorem Brownian.normalGap_law (h : Brownian μ B D) (hk : 0 < k) :
    MeasurePreserving (normalGap k ∘ B) μ (gaussianReal 0 (2*D)) := by
  have hs : MeasurePreserving (fun y : ℝ => (k:ℝ)⁻¹*y)
      (gaussianReal 0 ((k:ℝ≥0)^2 * (2*D))) (gaussianReal 0 (2*D)) := by
    refine ⟨by fun_prop,?_⟩
    rw [gaussianReal_map_const_mul,mul_zero]
    congr 1
    apply NNReal.eq
    simp only [NNReal.coe_mul,NNReal.coe_mk,NNReal.coe_pow,NNReal.coe_natCast]
    field_simp
  exact hs.comp (h.gap_law k)

private theorem Brownian.bridge_gaussian (h : Brownian μ B D) (k : ℕ) :
    IsGaussianProcess (Sum.elim (fun x : ℚ => fun ω => bridge k (B ω) x)
      (fun _ : Unit => normalGap k ∘ B)) μ := by
  apply h.gaussian.of_isGaussianProcess
  let a := (k:ℚ)^2
  rintro (x|u)
  · let I : Finset ℚ := {x,a,-a}
    let P (y : I) : (I → ℝ) →L[ℝ] ℝ := .proj y
    refine ⟨I, P ⟨x,by simp [I]⟩ -
      (clipPosition k x / (2*k)) • ((k:ℝ)⁻¹ •
        (P ⟨a,by simp [I]⟩ - P ⟨-a,by simp [I]⟩)),?_⟩
    exact fun _ => rfl
  · let I : Finset ℚ := {a,-a}
    let P (y : I) : (I → ℝ) →L[ℝ] ℝ := .proj y
    exact ⟨I,(k:ℝ)⁻¹ • (P ⟨a,by simp [I]⟩ - P ⟨-a,by simp [I]⟩),fun _ => rfl⟩

theorem Brownian.normalGap_cov (h : Brownian μ B D) (hk : 0 < k) :
    covariance (normalGap k ∘ B) (normalGap k ∘ B) μ = 2 * D := by
  have hv := (h.normalGap_law hk).measurable.aemeasurable (μ := μ)
  rw [covariance_self hv,← variance_id_map hv,(h.normalGap_law hk).map_eq,variance_id_gaussianReal]
  push_cast
  rfl

theorem Brownian.bridge_independent (h : Brownian μ B D) (hk : 0 < k) :
    IndepFun (bridge k ∘ B) (normalGap k ∘ B) μ := by
  have := h.gaussian.isProbabilityMeasure
  have hz := h.normalGap_law hk
  have hb := (measurable_bridge k).comp h.measurable
  have hm := (normalNorm_bound hz (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).finite
  have hi := (h.bridge_gaussian k).indepFun_of_covariance_eq_zero
    (fun x => (hb.eval (a := x)).aemeasurable) (fun _ => hz.measurable.aemeasurable)
  have hc (x : ℚ) (_ : Unit) :
      covariance (fun ω => bridge k (B ω) x) (normalGap k ∘ B) μ = 0 := by
    let r := clipPosition k x / (2*k)
    have he := covariance_sub_left (h.finite x) (hm.const_mul r) hm
    rw [covariance_const_mul_left,h.normalGap_cov hk] at he
    have hf : covariance (fun ω => B ω x) (normalGap k ∘ B) μ =
        (k:ℝ)⁻¹ * ((D:ℝ) * clipPosition k x) := by
      rw [← h.gap_cov]
      exact covariance_const_mul_right _
    rw [hf] at he
    apply he.trans
    unfold r
    field_simp
    ring
  exact (hi hc).comp measurable_id (measurable_pi_apply ())

end Response

end
end KPZ
