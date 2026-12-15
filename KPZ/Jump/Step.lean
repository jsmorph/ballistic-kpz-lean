module

public import KPZ.Jump.Linearize

@[expose] public section

namespace KPZ.Jump

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Comparison.Endpoint Set
open ProbabilityTheory Spatial

variable {F : Passage} {ν : FieldLaw} {σ : LineLaw} {τ : Time} {w : Pair} {f g : Line}
  {a b c d e l p q r s t u v x y z α β δ ε η : ℝ}
  {B C D H K L M N Q R U X Y Z : ℝ} {A T V : ℝ≥0} {i j n m k : ℕ}
open Response (NormBound)

theorem lower_atom (σ : LineLaw) (ν : FieldLaw) (τ : Time) (g : Line) (x : ℝ)
    (hp : |p| ≤ 1) (hq : |q| ≤ 1) :
    (∫ w, atom p q (gain τ g x w) ∂(σ.prod ν : Measure Pair)) ∈ Icc (exp (-1)) (exp 1) := by
  have hi := ((atom_test hp hq).comp (measurable_gain τ g x)).integrable (σ.prod ν : Measure Pair)
  constructor
  · simpa only [Function.comp_apply,integral_const,probReal_univ,one_smul] using
      integral_mono (integrable_const (exp (-1))) hi (fun w => (atom_bound hp hq _).1)
  simpa only [Function.comp_apply,integral_const,probReal_univ,one_smul] using
    integral_mono hi (integrable_const (exp 1)) (fun w => (atom_bound hp hq _).2)

theorem left_bound (σ : LineLaw) (ν : FieldLaw) (τ : Time) (a b : ℝ) (hp : |p| ≤ 1) :
    leftJump σ ν τ a b p ∈ Icc (exp (-1)) (exp 1) :=
  lower_atom _ _ _ _ _ (by norm_num) hp

theorem right_bound (σ : LineLaw) (ν : FieldLaw) (τ : Time) (b c : ℝ) (hq : |q| ≤ 1) :
    rightJump σ ν τ b c q ∈ Icc (exp (-1)) (exp 1) :=
  lower_atom _ _ _ _ _ hq (by norm_num)

theorem Uniform.first_order (h : Uniform σ ν τ d δ K)
    (ha : b-a = d) (hb : c-b = d) (hp : |p| ≤ 1) (hq : |q| ≤ 1) :
    |middleJump σ ν τ a b c p q - exp (phase τ p-phase τ q)| ≤
      2*(p-q)^2 + (exp 1 + (1+K) + 4)*δ := by
  let μ := (σ.prod ν : Measure Pair)
  let G := gain τ (linearDrift p) b
  have hm := h.norm b _ (one_lip hp)
  have hd : |(p-q)/2| ≤ 1 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [hp,hq,abs_sub p q]
  have hn : NormBound μ (fun w => (p-q)/2*G w) 2 K := by
    apply hm.mono_ae (measurable_const.mul (measurable_gain _ _ _)).aestronglyMeasurable
    filter_upwards with w
    rw [Pi.mul_apply,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hd
  have h₁ : NormBound μ (fun w => 1 + (p-q)/2*G w) 2 (1+K) :=
    (NormBound.const μ zero_le_one).add hn (by norm_num)
  have h₂ := (atom_test hp hq).comp (measurable_gain τ (slope a b c p q) b)
  have h₃ := almost_mean (NormBound.bounded h₂.measurable (exp_pos _).le h₂.bound)
    h₁ h.error.le (sq_nonneg (p-q)) (h.nearby b)
    (fun w hw => taylor hp hq (hw.middle ha hb h.short hp hq))
  have hi : Integrable (fun w => (p-q)/2*G w) μ := hn.finite.integrable (by norm_num)
  rw [integral_add (integrable_const _) hi,integral_const,probReal_univ,one_smul,
    integral_const_mul] at h₃
  change |middleJump σ ν τ a b c p q - (1 + (p-q)/2 * (∫ w, G w ∂μ))| ≤ _ at h₃
  have he : (∫ w, G w ∂μ) = τ.val*(p^2/4) := h.mean hp b
  rw [he] at h₃
  have hh := phase_linear h.time hp hq
  have hb' : (p-q)^2 ≤ 4 := by
    nlinarith only [sq_le_sq.mpr ((abs_sub p q).trans
      (show |p|+|q| ≤ |(2:ℝ)| by norm_num;linarith))]
  rw [abs_le] at h₃ hh ⊢
  constructor <;> linarith only [h₃,hh,mul_le_mul_of_nonneg_right hb' h.error.le]

@[simp] theorem diagonal (σ : LineLaw) (ν : FieldLaw) (τ : Time) (a b c p : ℝ) :
    middleJump σ ν τ a b c p p = 1 := by simp [middleJump]

@[simp] theorem left_zero (σ : LineLaw) (ν : FieldLaw) (τ : Time) (a b : ℝ) :
    leftJump σ ν τ a b 0 = 1 := by simp [leftJump]

theorem Uniform.ratio (h : Uniform σ ν τ d δ K) (hd : δ ≤ 1)
    (ha : b-a = d) (hb : c-b = d) (hp : |p| ≤ 1) (hq : |q| ≤ 1) :
    |leftJump σ ν τ a b p * middleJump σ ν τ a b c p q - leftJump σ ν τ a b q| ≤
      2*exp 1*cycleCost*δ := by
  have h₁ := h.cycle hd ha hb hp hq
  have h₂ := h.cycle hd ha hb hq hq
  rw [diagonal,mul_one] at h₂
  have hr := (right_bound σ ν τ b c hq).1
  have hr' := (exp_pos _).trans_le hr
  have he : |leftJump σ ν τ a b p * middleJump σ ν τ a b c p q - leftJump σ ν τ a b q| *
      rightJump σ ν τ b c q ≤ 2*cycleCost*δ := by
    rw [← abs_of_pos hr',← abs_mul,sub_mul,abs_le]
    rw [abs_le] at h₁ h₂
    constructor <;> linarith only [h₁,h₂]
  have hi := (mul_le_mul_of_nonneg_left hr (abs_nonneg _)).trans he
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)] at hi
  exact hi.trans_eq (by ring)

end
end KPZ.Jump
