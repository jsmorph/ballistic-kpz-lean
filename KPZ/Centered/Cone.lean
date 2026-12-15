module

public import KPZ.Centered.Level

@[expose] public section

namespace KPZ.Centered

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields Real

variable {t : ℝ≥0} {a u p A : ℝ} {x : ℤ}

def ConeEstimate (t : ℝ≥0) (a : ℝ) : Prop :=
  ∀ x : ℤ, |(x:ℝ)| ≤ t/2 →
    (clocks t).real {ω | 5*(t:ℝ)^(1/2+a) < |Q0 t 0 x ω-B t x|} ≤ 6*exp (-((t:ℝ)^(a/2)))

theorem Regime.cone (R : Regime) (ha : 0 < a) (ha' : a ≤ 1/2) :
    ∀ᶠ t : ℝ≥0 in atTop, ConeEstimate t a := by
  obtain ⟨J,hJ,h₂⟩ := R.second_moment
  have ht := NNReal.tendsto_coe_atTop.mpr tendsto_id
  have he := cone_accuracy (le_refl 0) (by norm_num : (1:ℝ)/2 < 1) zero_lt_one
    (show a/2+1/2 < 1/2+a by linarith) (by linarith)
  filter_upwards [h₂,he,eventually_ge_atTop 1,ht.eventually
    (exponential_beats (half_pos ha) 12 0), ht.eventually
    (exponential_beats (half_pos ha) (6*J*(speed+beta 1)^2) 2)] with t h₂ he ht hl hh x hx
  have ht' := NNReal.coe_pos.mpr (zero_lt_one.trans_le ht)
  have ht₀ : (1:ℝ) ≤ t := by exact_mod_cast ht
  have h₁ := he _ (one_le_rpow ht₀ (half_pos ha).le) le_rfl
  rw [mul_zero,zero_add,mul_one,one_mul] at h₁
  have hs : (clocks t).real {ω | (t:ℝ)^(1/2+a) < |Q0 t 0 x ω-shapeCost t 0 x|} ≤
      6*exp (-((t:ℝ)^(a/2))) := by
    refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) h₁
    intro ω hω hh
    have hu : |((x:ℝ)-↑(0:ℤ))/t| ≤ 1/2 := by
      rw [Int.cast_zero,sub_zero,abs_div,abs_of_pos ht',div_le_iff₀ ht']
      linarith
    exact not_lt_of_ge (AccuratePair.iff.mp (hh 0 x (by simp) hu)).2 hω
  obtain ⟨hf,hm⟩ := h₂ x hx
  simp only [id_eq] at hl hh
  rw [rpow_zero,mul_one] at hl
  have hl' : 6*exp (-((t:ℝ)^(a/2))) ≤ 1/2 := by linarith
  have hw : 6*exp (-((t:ℝ)^(a/2)))*(∫ ω, Q0 t 0 x ω ^ 2 ∂clocks t) ≤
      ((t:ℝ)^(1/2+a))^2 := by
    have hn := add_nonneg (B_nonneg t x) (beta_pos t).le
    have h₃ := hm.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hn (mass_upper ht x) 2) (zero_le_one.trans hJ))
    have h₄ := mul_le_mul_of_nonneg_left h₃
      (by positivity : 0 ≤ 6*exp (-((t:ℝ)^(a/2))))
    have h₅ := one_le_pow₀ (one_le_rpow ht₀ (show 0 ≤ 1/2+a by linarith)) (n := 2)
    rw [rpow_two] at hh
    linarith only [hh,h₄,h₅]
  have hm' := mean_close (measurable_Q0 _ _ _) hf (by positivity) (by positivity) hl' hs hw
  change |B t x-shapeCost t 0 x| ≤ _ at hm'
  rw [abs_sub_comm] at hm'
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) hs
  intro ω hω
  change 5*(t:ℝ)^(1/2+a) < |Q0 t 0 x ω-B t x| at hω
  change (t:ℝ)^(1/2+a) < |Q0 t 0 x ω-shapeCost t 0 x|
  linarith only [hω,hm',abs_sub_le (Q0 t 0 x ω) (shapeCost t 0 x) (B t x)]

theorem ConeEstimate.relative {W : ℝ} (h : ConeEstimate t a) (hx : |(x:ℝ)| ≤ t/2)
    (hr : (t:ℝ)^(1/2+a) ≤ W) (hu : 1 ≤ u) (hu' : u ≤ (t:ℝ)^(a/2))
    (hA : 5 ≤ A) (hp : 0 < p) : Relative t x u A p W := by
  have hw : 5*(t:ℝ)^(1/2+a) ≤ A*u^p*W :=
    mul_le_mul (hA.trans (le_mul_of_one_le_right (by linarith) (one_le_rpow hu hp.le))) hr
      (by positivity) (mul_nonneg (by linarith) (zero_le_one.trans (one_le_rpow hu hp.le)))
  refine (measureReal_mono (fun ω hω => hw.trans_lt hω) (measure_ne_top _ _)).trans
    ((h x hx).trans ?_)
  exact mul_le_mul (by norm_num) (exp_le_exp.mpr (neg_le_neg hu')) (by positivity) (by norm_num)

end
end KPZ.Centered
