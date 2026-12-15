module

public import KPZ.Jump.Powers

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

def differences (l : ℝ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0,t => f t
  | n+1,t => (differences l f n (t+l)-differences l f n t)/l

theorem differences_bound {f g : ℝ → ℝ}
    (h : ∀ x : ℝ, 0 ≤ x → x ≤ 1/2 → |f x-g x| ≤ B)
    (hl : 0 < l) (ht : 0 ≤ t) (hk : t+k*l ≤ 1/2) :
    |differences l f k t - differences l g k t| ≤ (2/l)^k * B := by
  induction k generalizing t with
  | zero =>
    rw [differences,differences,pow_zero,one_mul]
    exact h _ ht (by simpa using hk)
  | succ k ih =>
    push_cast at hk
    have h₁ := ih (t := t+l) (by positivity) (by linarith)
    have h₂ := ih ht (by linarith)
    rw [differences,differences,← sub_div,sub_sub_sub_comm,abs_div,abs_of_pos hl]
    apply le_trans (div_le_div_of_nonneg_right
      ((abs_sub _ _).trans (add_le_add h₁ h₂)) hl.le)
    rw [pow_succ]
    exact le_of_eq (by ring)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X₀ U₀ : Ω → ℝ}

theorem Exponential.weighted [IsFiniteMeasure μ] (h : Exponential μ X₀)
    (hU : Test 1 U₀) (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
    Integrable (fun w => exp (t*X₀ w)*U₀ w) μ := by
  have he : NormBound μ (fun w => exp (t*X₀ w)) 2 (2*expCost) := by
    apply h.moment.mono_ae (measurable_const.mul h.measurable).exp.aestronglyMeasurable
    filter_upwards with w
    simp only [Pi.mul_apply,abs_of_pos (exp_pos _),exp_le_exp]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) ht).trans
      ((mul_le_mul_of_nonneg_right ht' (abs_nonneg _)).trans_eq (by ring))
  exact (norm_weight he hU zero_le_one).finite.integrable (by norm_num)

def transform (μ : Measure Ω) (X U : Ω → ℝ) (t : ℝ) :=
  ∫ w, exp (t*X w)*U w ∂μ

def integrandAt (l t : ℝ) (k : ℕ) (X U : Ω → ℝ) (w : Ω) :=
  exp (t*X w)*slopeExp l (X w)^k*U w

theorem Exponential.difference [IsFiniteMeasure μ] (h : Exponential μ X₀) (hU : Test 1 U₀)
    (hl : 0 < l) (ht : 0 ≤ t) (hk : t+k*l ≤ 1/2) :
    Integrable (integrandAt l t k X₀ U₀) μ ∧
    differences l (transform μ X₀ U₀) k t = ∫ w, integrandAt l t k X₀ U₀ w ∂μ := by
  induction k generalizing t with
  | zero =>
    unfold integrandAt
    simp only [differences,transform,pow_zero,mul_one]
    exact ⟨h.weighted hU ht (by simpa using hk),trivial⟩
  | succ k ih =>
    push_cast at hk
    obtain ⟨h₁,he⟩ := ih (t := t+l) (by positivity) (by linarith)
    obtain ⟨h₂,hf⟩ := ih ht (by linarith)
    have hi : integrandAt l t (k+1) X₀ U₀ =
        fun w => (integrandAt l (t+l) k X₀ U₀ w - integrandAt l t k X₀ U₀ w)/l := by
      funext w
      simp only [integrandAt,pow_succ,slopeExp,add_mul,exp_add]
      ring
    rw [hi,differences,he,hf,integral_div,integral_sub h₁ h₂]
    exact ⟨(h₁.sub h₂).div_const _,rfl⟩

theorem Exponential.approximate [IsProbabilityMeasure μ]
    (h : Exponential μ X₀) (hU : Test 1 U₀) (hl : 0 < l) (hk : k*l ≤ 1/4) :
    |differences l (transform μ X₀ U₀) k 0 - ∫ w, X₀ w^k*U₀ w ∂μ| ≤
      approxCost k*l*(2*expCost) := by
  obtain ⟨hi,he⟩ := h.difference hU hl (le_refl (0:ℝ))
    (k := k) (by linarith)
  have h₁ := (norm_weight (h.norm k) hU zero_le_one).finite.integrable (by norm_num)
  rw [he,← integral_sub hi h₁]
  have h₀ := mul_nonneg (approxCost_nonneg k) hl.le
  refine (NormBound.mono_ae (h.moment.const_mul h₀)
    ((hi.sub h₁).aestronglyMeasurable) ?_).mean (by norm_num)
  filter_upwards with w
  simp only [Pi.sub_apply,integrandAt,zero_mul,exp_zero,one_mul,← sub_mul,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hU.bound _)).trans
    ((approx_power hl hk _).trans (by rw [abs_of_nonneg (approxCost_nonneg k),abs_of_pos hl,abs_of_pos (exp_pos _)]))

theorem Exponential.compare {Ξ : Type} [MeasurableSpace Ξ] {π₀ : Measure Ξ} {Y₀ V₀ : Ξ → ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure π₀]
    (h : Exponential μ X₀) (h' : Exponential π₀ Y₀)
    (hU : Test 1 U₀) (hV : Test 1 V₀) (hl : 0 < l) (hk : k*l ≤ 1/4)
    (hfg : ∀ t : ℝ, 0 ≤ t → t ≤ 1/2 →
      |transform μ X₀ U₀ t - transform π₀ Y₀ V₀ t| ≤ B) :
    |(∫ w, X₀ w^k*U₀ w ∂μ) - ∫ w, Y₀ w^k*V₀ w ∂π₀| ≤
      2*approxCost k*l*(2*expCost) + (2/l)^k * B := by
  have ha := h.approximate hU hl hk
  have hb := h'.approximate hV hl hk
  have hc := differences_bound hfg hl (le_refl (0:ℝ)) (k := k) (by linarith)
  rw [abs_le] at ha hb hc ⊢
  constructor <;> linarith only [ha,hb,hc]

end
end KPZ.Jump
