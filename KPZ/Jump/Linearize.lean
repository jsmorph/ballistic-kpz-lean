module

public import KPZ.Jump.Cycle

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

theorem almost_mean {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {φ ψ : Ω → ℝ} {P : Ω → Prop}
    (hφ : NormBound μ φ 2 B) (hψ : NormBound μ ψ 2 C)
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (h : Except μ (δ^2) P)
    (he : ∀ w, P w → |φ w - ψ w| ≤ ε) :
    |(∫ x, φ x ∂μ) - ∫ x, ψ x ∂μ| ≤ ε + (B+C+ε)*δ := by
  let U (w : Ω) := clamp (-ε) ε (φ w-ψ w)
  have hi := hφ.sub hψ (by norm_num)
  have hm : AEStronglyMeasurable U μ := by
    have hc : Continuous (clamp (-ε) ε) := by unfold clamp;fun_prop
    exact hc.comp_aestronglyMeasurable hi.finite.aestronglyMeasurable
  have hn : NormBound μ U 2 ε :=
    (NormBound.const μ hε).mono_ae hm (ae_of_all _ fun w =>
      (abs_le.mpr (clamp_mem (neg_le_self hε) _)).trans (le_abs_self _))
  have hh := rare hi hn hδ h (fun w hw => by
    have hx := abs_le.mp (he w hw)
    change φ w-ψ w = U w
    simp only [U,clamp,max_eq_left hx.1,min_eq_left hx.2])
  rw [← integral_sub (hφ.finite.integrable (by norm_num)) (hψ.finite.integrable (by norm_num))]
  have hg := hn.mean (by norm_num)
  simp only [Pi.sub_apply] at hh
  rw [abs_le] at hg hh ⊢
  constructor <;> linarith only [hh,hg]

theorem taylor (hp : |p| ≤ 1) (hq : |q| ≤ 1)
    (hx : |clip x - y| ≤ |p-q|) :
    |atom p q x - (1 + (p-q)/2*y)| ≤ (p-q)^2 := by
  have hk := clip_bound x
  have hb : |(p-q)/2 * clip x| ≤ 1 := by
    rw [abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (mul_le_of_le_one_right (by positivity) hk).trans (by linarith [abs_sub p q])
  have ha := abs_exp_sub_one_sub_id_le hb
  have he := mul_le_mul_of_nonneg_left hx (abs_nonneg ((p-q)/2))
  rw [← abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),div_mul_eq_mul_div |p-q|,
    ← sq,sq_abs] at he
  have hs := mul_le_mul_of_nonneg_left (sq_le_sq.mpr (hk.trans (le_abs_self _))) (sq_nonneg (p-q))
  unfold atom
  rw [abs_le] at ha he ⊢
  constructor <;> linarith only [ha,he,hs,sq_nonneg (p-q)]

def phase (τ : Time) (p : ℝ) := τ.val*p^3/24

theorem phase_small (ht : τ.val ≤ 1) (hp : |p| ≤ 1) : |phase τ p| ≤ 1 := by
  rw [phase,abs_div,abs_mul,abs_of_pos (show 0 < τ.val from τ.property),abs_pow,
    abs_of_pos (by norm_num : (0:ℝ)<24)]
  exact le_trans (div_le_div_of_nonneg_right
    (mul_le_mul ht (pow_le_one₀ (abs_nonneg _) hp) (by positivity) zero_le_one)
    (by norm_num)) (by norm_num)

theorem phase_linear (ht : τ.val ≤ 1) (hp : |p| ≤ 1) (hq : |q| ≤ 1) :
    |exp (phase τ p-phase τ q) - (1+(p-q)/2*(τ.val*(p^2/4)))| ≤ (p-q)^2 := by
  have hp' : |p^2| ≤ 1 := by rw [abs_pow];exact pow_le_one₀ (abs_nonneg _) hp
  have hq' : |q^2| ≤ 1 := by rw [abs_pow];exact pow_le_one₀ (abs_nonneg _) hq
  have hm : |p*q| ≤ 1 := by rw [abs_mul];simpa using mul_le_mul hp hq (abs_nonneg _) zero_le_one
  have h₁ : |p^2+p*q+q^2| ≤ 3 := by
    linarith only [abs_add_le (p^2+p*q) (q^2),abs_add_le (p^2) (p*q),hp',hq',hm]
  have h₂ : |2*p+q| ≤ 3 := by
    linarith only [abs_add_le (2*p) q,hq,show |2*p| ≤ 2 by rw [abs_mul];norm_num;linarith]
  have hx : |phase τ p - phase τ q| ≤ |p-q|/8 := by
    rw [show phase τ p - phase τ q = τ.val*(p-q)*(p^2+p*q+q^2)/24 by unfold phase;ring,
      abs_div,abs_mul,abs_mul,abs_of_pos (show 0 < τ.val from τ.property),
      abs_of_pos (by norm_num : (0:ℝ)<24)]
    have hi := mul_le_mul (mul_le_mul_of_nonneg_right ht (abs_nonneg (p-q))) h₁
      (abs_nonneg _) (by positivity)
    linarith only [hi]
  have ha := abs_exp_sub_one_sub_id_le (hx.trans (by linarith [abs_sub p q]))
  have hs := sq_le_sq.mpr (hx.trans (le_abs_self _))
  rw [div_pow,sq_abs] at hs
  have he : |phase τ p - phase τ q - (p-q)/2*(τ.val*(p^2/4))| ≤ (p-q)^2/8 := by
    rw [show phase τ p - phase τ q - (p-q)/2*(τ.val*(p^2/4)) =
      -(τ.val*(p-q)^2*(2*p+q))/24 by unfold phase;ring,abs_div,abs_neg,abs_mul,abs_mul,abs_pow,
      sq_abs,abs_of_pos (show 0 < τ.val from τ.property),abs_of_pos (by norm_num : (0:ℝ)<24)]
    linarith only [mul_le_mul (mul_le_mul_of_nonneg_right ht (sq_nonneg (p-q))) h₂
      (abs_nonneg _) (by positivity)]
  rw [abs_le] at ha he ⊢
  constructor <;> linarith only [ha,he,hs,sq_nonneg (p-q)]

end
end KPZ.Jump
