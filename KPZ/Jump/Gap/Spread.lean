module

public import KPZ.Jump.Gap.Data
public import KPZ.Jump.Gap.Gaussian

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

def spread (t : ℝ) := √(2*(buffer t - short t))

theorem spread_sq (ht : 2 ≤ t) :
    spread t ^ 2 = 2*(buffer t-short t) := by
  have hs := short_pos (show 0 < t by linarith)
  exact sq_sqrt (by linarith [buffer_short ht])

theorem spread_lower (ht : 2 ≤ t) : 1/t^9 ≤ spread t := by
  apply le_of_sq_le_sq _ (show 0 ≤ spread t from sqrt_nonneg _)
  rw [spread_sq ht,div_pow,← pow_mul,one_pow,show 9*2=18 by rfl]
  change buffer t ≤ _
  linarith [buffer_short ht]

theorem spread_pos (ht : 2 ≤ t) : 0 < spread t :=
  lt_of_lt_of_le (one_div_pos.mpr (pow_pos (by linarith) _)) (spread_lower ht)

theorem spread_ratio (ht : 2 ≤ t) :
    √(short t) / spread t ≤ 1/√t := by
  have ht' : 0 < t := by linarith
  have hs := spread_pos ht
  rw [div_le_div_iff₀ hs (by positivity),one_mul]
  exact le_trans (le_of_eq (by rw [← sqrt_mul (short_pos ht').le,
    show short t*t=(1/t^9)^2 by unfold short;field_simp,sqrt_sq (by positivity)]))
    (spread_lower ht)

theorem height_short (ht : 1 ≤ t) (hτ : AtScale t τ) :
    canonicalHeight τ ≤ √(short t) := by
  have ht' := zero_lt_one.trans_le ht
  apply le_of_sq_le_sq _ (sqrt_nonneg _)
  rw [sq_sqrt (short_pos ht').le,hτ.height ht',short]
  field_simp
  exact ht

theorem spread_law (ht : 2 ≤ t) (hz : b-z = buffer t) (ha : b-a = short t) :
    MeasurePreserving (fun v => spread t*v) standard (incrementLaw z a) := by
  have h₁ := short_pos (show 0 < t by linarith)
  have h₂ : 0 ≤ a-z := by linarith [buffer_short ht]
  refine ⟨by fun_prop,?_⟩
  rw [standard,gaussianReal_map_const_mul,mul_zero,mul_one,incrementLaw]
  congr 1
  apply NNReal.eq
  rw [NNReal.coe_mul,NNReal.coe_ofNat,NNReal.coe_mk,spread_sq ht,coe_toNNReal _ h₂]
  linarith

open Response (normalNorm normalNorm_scale normalNorm_bound normalNorm_nonneg)

theorem scaled_norm (h : Normalized σ ν) {q : ℝ≥0∞} (hq : 1 ≤ q) (hq' : q ≠ ∞) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ t : ℝ, 2 ≤ t → ∀ τ : Time, AtScale t τ → ∀ a b : ℝ,
      b-a = short t → NormBound (σ.prod ν : Measure Pair)
        (fun w => bridge τ a b w / spread t) q (B / √t) := by
  obtain ⟨C,hC,hb⟩ := normalized_norms h.bounds 2 1 hq hq'
  have hg := normalNorm_nonneg 2 q
  refine ⟨normalNorm 2 q+C,by linarith,?_⟩
  intro t ht τ hτ a b ha
  have ht' : 1 ≤ t := by linarith
  have hw := short_pos (zero_lt_one.trans_le ht')
  have hi := spread_pos ht
  have h₁ := normalNorm_bound (gap_law h.brownian
    (show a ≤ b by linarith only [hw,ha])) hq'
  rw [ha,mul_comm (2:ℝ≥0),normalNorm_scale,Real.coe_toNNReal _ hw.le] at h₁
  have hf : MeasurePreserving Prod.fst (σ.prod ν : Measure Pair) σ := measurePreserving_fst
  have h₂ := hb τ (hτ.small ht') b _ zero_lip
  have h₃ : NormBound (σ.prod ν : Measure Pair) (fun w => clip (gain τ 0 b w)) q
      (C*√(short t)) := by
    apply (h₂.mono (mul_le_mul_of_nonneg_left (height_short ht' hτ) (zero_le_one.trans hC))).mono_ae
      ((continuous_clip.measurable.comp (measurable_gain _ _ _)).aestronglyMeasurable)
    filter_upwards with w
    simpa only [Function.comp_apply,clip_eq (by norm_num : |(0:ℝ)| ≤ 1),sub_zero] using
      clip_lipschitz (gain τ 0 b w) 0
  have he := (((h₁.comp hf).add h₃ hq).const_mul (inv_nonneg.mpr hi.le))
  refine (he.mono ?_).congr (ae_of_all _ fun w => ?_)
  · rw [← add_mul,← div_eq_inv_mul,mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left (spread_ratio ht)
      (by linarith)).trans_eq (by ring)
  simp only [Function.comp_apply,Pi.add_apply,bridge,div_eq_inv_mul]

theorem scaled_power (h : Normalized σ ν) (k : ℕ) (hk : 1 ≤ k) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ t : ℝ, 2 ≤ t → ∀ τ : Time, AtScale t τ → ∀ a b : ℝ,
      b-a = short t → NormBound (σ.prod ν : Measure Pair)
        (fun w => |bridge τ a b w / spread t|^k) 1 ((B / √t)^k) := by
  have hk' : 1 ≤ (k : ℝ≥0∞) := by exact_mod_cast hk
  obtain ⟨B,hB,hb⟩ := scaled_norm h hk' (by finiteness)
  refine ⟨B,hB,fun t ht τ hτ a b ha => ?_⟩
  have hi := hb t ht τ hτ a b ha
  rw [show (k : ℝ≥0∞) = 1 * ENNReal.ofReal (k:ℝ) by simp] at hi
  simpa using hi.abs_rpow (show 0 < (k:ℝ) by exact_mod_cast hk)

end
end KPZ.Jump
