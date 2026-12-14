module

public import KPZ.Response.ClippedCovariance
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open ProbabilityTheory
open scoped ENNReal

private theorem mixed_bound {x x' y z a : ℝ} (hx : |x| ≤ a) (hx' : |x'| ≤ a)
    (hy : |y| ≤ a) (hz : |z| ≤ a) : |(x-x') * (y-z)^2| ≤ 8*a^3 := by
  have h₁ := (abs_sub _ _).trans (add_le_add hx hx')
  have h₂ := (abs_sub _ _).trans (add_le_add hy hz)
  rw [abs_mul,abs_pow]
  exact (mul_le_mul h₁ (pow_le_pow_left₀ (abs_nonneg _) h₂ 2) (sq_nonneg _)
    ((abs_nonneg _).trans h₁)).trans_eq (by ring)

private theorem max_sixth_le (x y : ℝ) : max x y ^ 6 ≤ x^6 + y^6 := by
  rcases max_choice x y with h|h <;> rw [h]
  · exact le_add_of_nonneg_right (by positivity)
  · exact le_add_of_nonneg_left (by positivity)

private theorem cutoff_error {H : ℝ} (hH : 0 < H) (x x' y z : ℝ) :
    |(x-x') * (y-z)^2 - (clipped H x - clipped H x') * (clipped H y - clipped H z)^2| ≤
      16 / H^3 * (x^6 + x'^6 + (y^6 + z^6)) := by
  let M := max (max |x| |x'|) (max |y| |z|)
  have hm : max (max |x| |x'|) (max |y| |z|) ≤ M := le_rfl
  obtain ⟨⟨hx,hx'⟩,hy,hz⟩ := (show (|x| ≤ M ∧ |x'| ≤ M) ∧ |y| ≤ M ∧ |z| ≤ M by
    simpa only [max_le_iff] using hm)
  rcases le_total M H with hu|hu
  · rw [clipped_of_le (hx.trans hu),clipped_of_le (hx'.trans hu),
      clipped_of_le (hy.trans hu),clipped_of_le (hz.trans hu),sub_self,abs_zero]
    positivity
  have h₁ := mixed_bound hx hx' hy hz
  have h₂ := mixed_bound ((clipped_abs H x hH.le).trans hx) ((clipped_abs H x' hH.le).trans hx')
    ((clipped_abs H y hH.le).trans hy) ((clipped_abs H z hH.le).trans hz)
  have h₃ : M^6 ≤ x^6 + x'^6 + (y^6 + z^6) := by
    have he := (max_sixth_le (max |x| |x'|) (max |y| |z|)).trans
      (add_le_add (max_sixth_le _ _) (max_sixth_le _ _))
    simpa only [M,Even.pow_abs (by decide : Even 6)] using he
  apply le_trans ((abs_sub _ _).trans (add_le_add h₁ h₂))
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have hM := hH.trans_le hu
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hH.le hu 3) (by positivity))
  linarith

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'} {X Y Z : Ω → ℝ} {U V W : Ω' → ℝ} {ε H K : ℝ}

structure SixthBound (μ : Measure Ω) (X : Ω → ℝ) (K : ℝ) : Prop where
  finite : MemLp X 6 μ
  bound : (∫ ω, X ω ^ 6 ∂μ) ≤ K

theorem SixthBound.integrable (h : SixthBound μ X K) : Integrable (fun ω => X ω ^ 6) μ := by
  have hx : MemLp X ((6 : ℕ) : ℝ≥0∞) μ := by simpa using h.finite
  simpa only [Real.norm_eq_abs,Even.pow_abs (by decide : Even 6)] using
    hx.integrable_norm_pow (by decide)

theorem squaredGap_memLp (hY : MemLp Y 4 μ) (hZ : MemLp Z 4 μ) :
    MemLp (squaredGap Y Z) 2 μ := by
  have hy : MemLp (Y-Z) ((4 : ℕ) : ℝ≥0∞) μ := by simpa using hY.sub hZ
  have hm : AEMeasurable (squaredGap Y Z) μ := hy.aemeasurable.pow_const 2
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  simpa only [squaredGap,Pi.sub_apply,Real.norm_eq_abs,Even.pow_abs (by decide : Even 4),
    ← pow_mul,show 2*2 = 4 by decide] using hy.integrable_norm_pow (by decide)

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

private def paired (X Y Z : Ω → ℝ) (p : Ω × Ω) :=
  (X p.1 - X p.2) * (Y p.1 - Z p.1)^2

private theorem paired_integral (hX : MemLp X 2 μ) (hY : MemLp Y 4 μ) (hZ : MemLp Z 4 μ) :
    Integrable (paired X Y Z) (μ.prod μ) ∧
    (∫ p, paired X Y Z p ∂μ.prod μ) = mixedCov μ X Y Z := by
  have hG := squaredGap_memLp hY hZ
  have h₁ := (hX.integrable_mul hG).comp_fst μ
  have h₂ := (hG.integrable (by norm_num)).mul_prod (hX.integrable (by norm_num))
  have he : paired X Y Z = (fun p : Ω × Ω => (X * squaredGap Y Z) p.1) -
      (fun p => squaredGap Y Z p.1 * X p.2) := by
    funext p
    simp only [paired,Pi.sub_apply,Pi.mul_apply,squaredGap]
    ring
  rw [he]
  refine ⟨h₁.sub h₂,?_⟩
  rw [integral_sub' h₁ h₂,integral_fun_fst,probReal_univ,one_smul,integral_prod_mul,
    mixedCov,covariance_eq_sub hX hG,mul_comm (∫ x, squaredGap Y Z x ∂μ)]

theorem clipped_memLp (hX : MemLp X 2 μ) (hH : 0 ≤ H) (p : ℝ≥0∞) :
    MemLp (clipped H ∘ X) p μ := by
  have hm : AEMeasurable (clipped H ∘ X) μ :=
    aemeasurable_const.max (aemeasurable_const.min hX.aemeasurable)
  apply MemLp.of_bound hm.aestronglyMeasurable H
  exact Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact clipped_bounds hH _

theorem mixedCov_cutoff (hH : 0 < H) (hX : SixthBound μ X K) (hY : SixthBound μ Y K)
    (hZ : SixthBound μ Z K) :
    |mixedCov μ X Y Z - mixedCov μ (clipped H ∘ X) (clipped H ∘ Y) (clipped H ∘ Z)| ≤
      64 * K / H^3 := by
  have hx := hX.finite.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 6)
  have hy := hY.finite.mono_exponent (by norm_num : (4 : ℝ≥0∞) ≤ 6)
  have hz := hZ.finite.mono_exponent (by norm_num : (4 : ℝ≥0∞) ≤ 6)
  obtain ⟨hi,he⟩ := paired_integral hx hy hz
  obtain ⟨hi',he'⟩ := paired_integral (clipped_memLp hx hH.le _)
    (clipped_memLp (hy.mono_exponent (by norm_num)) hH.le _)
    (clipped_memLp (hz.mono_exponent (by norm_num)) hH.le _)
  rw [← he,← he',← integral_sub hi hi',← Real.norm_eq_abs]
  let f (p : Ω × Ω) := X p.1 ^ 6 + X p.2 ^ 6
  let g (p : Ω × Ω) := Y p.1 ^ 6 + Z p.1 ^ 6
  have hf : Integrable f (μ.prod μ) := (hX.integrable.comp_fst _).add (hX.integrable.comp_snd _)
  have hg : Integrable g (μ.prod μ) := (hY.integrable.comp_fst _).add (hZ.integrable.comp_fst _)
  apply le_trans (norm_integral_le_of_norm_le ((hf.add hg).const_mul (16/H^3)) ?_)
  · rw [integral_const_mul,integral_add' hf hg]
    unfold f g
    rw [integral_add (hX.integrable.comp_fst _) (hX.integrable.comp_snd _),
      integral_add (hY.integrable.comp_fst _) (hZ.integrable.comp_fst _),
      integral_fun_fst (fun ω => X ω^6),integral_fun_snd (fun ω => X ω^6),
      integral_fun_fst (fun ω => Y ω^6),integral_fun_fst (fun ω => Z ω^6),
      probReal_univ,one_smul,one_smul,one_smul]
    apply le_trans (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add hX.bound hX.bound) (add_le_add hY.bound hZ.bound)) (by positivity))
    exact le_of_eq (by ring)
  · refine Eventually.of_forall fun p => ?_
    rw [Real.norm_eq_abs]
    exact cutoff_error hH (X p.1) (X p.2) (Y p.1) (Z p.1)

theorem PricesClose.covariance (h : PricesClose μ X Y Z ν U V W ε) (hH : 0 < H)
    (hX : SixthBound μ X K) (hY : SixthBound μ Y K) (hZ : SixthBound μ Z K)
    (hU : SixthBound ν U K) (hV : SixthBound ν V K) (hW : SixthBound ν W K) :
    |mixedCov μ X Y Z - mixedCov ν U V W| ≤ 384*H^2*ε + 128*K/H^3 := by
  have h₁ := mixedCov_cutoff hH hX hY hZ
  have h₂ := mixedCov_cutoff hH hU hV hW
  have h₃ := h.clipped_covariance hH
  rw [abs_sub_comm] at h₂
  exact ((abs_sub_le _ _ _).trans (add_le_add h₁
    ((abs_sub_le _ _ _).trans (add_le_add h₃ h₂)))).trans_eq (by ring)

end Response

end
end KPZ
