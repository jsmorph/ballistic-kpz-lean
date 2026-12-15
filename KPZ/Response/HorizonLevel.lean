module

public import KPZ.Response.HorizonScale

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

open KPZ.Response.Trials

namespace Shell

open Calibration Fields Comparison.Endpoint Comparison.Shape Annulus Geometry
open Band

open Coarse

variable {d : ComparisonData} {g : Descent} {F L M T : ℝ} {t j l : ℕ}

def Descent.weight (g : Descent) (d : ComparisonData) :=
  d.Z*(5+4*(g.m:ℝ)) + log 3

theorem Descent.weight_pos (g : Descent) (d : ComparisonData) : 0 < g.weight d := by
  have h := zero_lt_one.trans_le d.confidence
  have h' := log_pos (show (1:ℝ) < 3 by norm_num)
  unfold weight
  positivity

theorem Descent.level (g : Descent) (d : ComparisonData) (l : ℕ)
    (ht : 1 ≤ (t:ℝ)) (hj : j ≤ t+3) : d.level (g.index l j) l ≤ g.weight d*t := by
  have h₁ : (j:ℝ) ≤ (t:ℝ)+3 := by exact_mod_cast hj
  have h₂ : (j:ℝ) ≤ 4*t := by linarith only [ht,h₁]
  have h₃ := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) g.m)
  have h₄ := le_mul_of_one_le_right
    (log_nonneg (show (1:ℝ) ≤ 3 by norm_num)) ht
  have h₅ : ((g.index l j:ℕ):ℤ)-l = ((4+g.m*j:ℕ):ℤ) := by
    unfold index
    push_cast
    ring
  rw [ComparisonData.level,severity,h₅,Int.natAbs_natCast,weight]
  push_cast
  linarith only [h₄,mul_le_mul_of_nonneg_left h₃ (zero_le_one.trans d.confidence),
    mul_le_mul_of_nonneg_left ht (zero_le_one.trans d.confidence)]

theorem Descent.level_power (g : Descent) (d : ComparisonData) (l : ℕ)
    (ht : 1 ≤ (t:ℝ)) (hj : j ≤ t+3) :
    (d.level (g.index l j) l)^d.p ≤ (g.weight d)^d.p*(t:ℝ)^d.p := by
  rw [← mul_rpow (g.weight_pos d).le (zero_le_one.trans ht)]
  exact rpow_le_rpow (zero_le_one.trans (d.level_ge _ _)) (g.level d l ht hj)
    (zero_le_one.trans d.exponent)

theorem Descent.start_size (g : Descent) (d : ComparisonData) (hF : 1 ≤ F) :
    ∀ᶠ t : ℕ in atTop, ∀ l j : ℕ, j ≤ t+3 →
      2*(g.K:ℝ)^3 * (F*(1+1+(1+4*speed)+(d.level (g.index l j) l)^d.p)) ≤ 2^t := by
  let C := 1+1+(1+4*speed)
  have hs := speed_pos
  have hC : 0 < C := by unfold C; positivity
  have hF' := zero_lt_one.trans_le hF
  filter_upwards [powers (2*(g.K:ℝ)^3*F*(C+(g.weight d)^d.p)) d.p,eventually_ge_atTop 1]
    with t h ht l j hj
  have h₁ : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have h₂ := g.level_power d l h₁ hj
  have h₃ := le_mul_of_one_le_right hC.le (one_le_rpow h₁ (zero_le_one.trans d.exponent))
  refine le_trans ?_ h
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add h₃ h₂) hF'.le) (by positivity : 0 ≤ 2*(g.K:ℝ)^3)).trans_eq (by ring)

def ceiling (g : Descent) (d : ComparisonData) (F L : ℝ) :=
  g.weight d + (log (2+6*F)+log (2+L))

theorem ceiling_pos (g : Descent) (d : ComparisonData) (hF : 1 ≤ F) (hL : 0 < L) :
    0 < ceiling g d F L := by
  have h := g.weight_pos d
  have h₁ := log_pos (by linarith only [hF] : 1 < 2+6*F)
  have h₂ := log_pos (by linarith only [hL] : 1 < 2+L)
  unfold ceiling
  positivity

theorem size_le (hF : 1 ≤ F) (hL : 0 < L) (ht : 1 ≤ (t:ℝ)) (hj : j ≤ t+3)
    (hp : (d.level (g.index l j) l)^d.p ≤ 2^t)
    (hM : 0 ≤ M)
    (hm : M ≤ F*(1+1+(1+2*L^t)+(d.level (g.index l j) l)^d.p)) :
    size d.Z (g.index l j) l M ≤ ceiling g d F L*t := by
  have hF' := zero_le_one.trans hF
  have h₁ := one_le_pow₀ (show 1 ≤ 2+L by linarith only [hL]) (n := t)
  have h₂ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
    (le_add_of_nonneg_right hL.le) t
  have h₃ := pow_le_pow_left₀ hL.le (le_add_of_nonneg_left zero_le_two) t
  have h₄ : 2+M ≤ (2+6*F)*(2+L)^t := by
    linarith only [h₁,hm,mul_le_mul_of_nonneg_left h₁ hF',
      mul_le_mul_of_nonneg_left h₃ hF',mul_le_mul_of_nonneg_left (hp.trans h₂) hF']
  have h₅ := log_le_log (by positivity) h₄
  rw [log_mul (by positivity) (by positivity),log_pow] at h₅
  have h₆ := le_mul_of_one_le_right (log_nonneg (by linarith only [hF] : 1 ≤ 2+6*F)) ht
  change d.level (g.index l j) l + log (2+M) ≤ _
  unfold ceiling
  linarith only [g.level d l ht hj,h₅,h₆]

theorem uniform_power (g : Descent) (d : ComparisonData) (hF : 1 ≤ F) (hL : 0 < L) :
    ∃ U : ℝ, 0 < U ∧ ∀ᶠ t : ℕ in atTop, ∀ {l j : ℕ}, j ≤ t+3 →
      ∀ {M : ℝ}, 0 ≤ M → M ≤ F*(1+1+(1+2*L^t)+(d.level (g.index l j) l)^d.p) →
        d.uniform (g.index l j) l M ≤ U*(t:ℝ)^d.p := by
  have h₀ := ceiling_pos g d hF hL
  have hc := d.constant_pos
  refine ⟨d.constant*(ceiling g d F L)^d.p*2^d.γ,by positivity,?_⟩
  filter_upwards [powers ((g.weight d)^d.p) d.p,eventually_ge_atTop 1]
    with t h ht l j hj M hM hm
  have h₁ : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have h₂ := size_le hF hL h₁ hj ((g.level_power d l h₁ hj).trans h) hM hm
  have h₃ := rpow_le_rpow (zero_le_one.trans (size_ge d.confidence hM _ _)) h₂
    (zero_le_one.trans d.exponent)
  rw [mul_rpow h₀.le (zero_le_one.trans h₁)] at h₃
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₃ hc.le)
    (by positivity : 0 ≤ (2:ℝ)^d.γ)).trans_eq (by ring)

end Shell

end Coordinates

end Response

end
end KPZ
