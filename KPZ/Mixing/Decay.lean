module

public import KPZ.Mixing.Limit

@[expose] public section

namespace KPZ.Mixing

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Profiles Real ProbabilityTheory

variable {σ : LineLaw} {a b r H A B η : ℝ}

theorem RegularLaw.normal_bound (h : RegularLaw σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → ∀ a,
      Response.NormBound (σ : Measure Line) (normal σ t a) 8 C := by
  obtain ⟨C,hC,h₈⟩ := h.moments
  refine ⟨C,hC,fun t ht a => ?_⟩
  have hp := h.positive ht
  have hh := h₈ a (a+t) (by linarith)
  rw [add_sub_cancel_left] at hh
  exact (hh.const_mul (inv_pos.mpr hp).le).mono (by field_simp; exact le_rfl)

private theorem test (hH : 1 ≤ H) :
    LipschitzWith 1 (fun x => Response.truncSquare H x / (2*H^2)) := by
  have h := Response.square_test (zero_lt_one.trans_le hH) (ℓ := 1) (by simpa)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa [Real.dist_eq] using h.lipschitz x y

private theorem truncation (hr : 1 ≤ r) (A B η : ℝ) :
    4 * A^6/(r^(η/6))^2 + 4*(r^(η/6))^4 * (B*(1/r)^η) =
      4*(A^6+B) * r^(-(η/3)) := by
  have hr' := zero_lt_one.trans_le hr
  have hx : (1/r)^η = ((r^(η/6))⁻¹)^6 := by
    rw [one_div,inv_rpow hr'.le,inv_pow,← rpow_mul_natCast hr'.le]
    congr 2
    push_cast
    ring
  have hy : r^(-(η/3)) = ((r^(η/6))⁻¹)^2 := by
    rw [rpow_neg hr'.le,inv_pow,← rpow_mul_natCast hr'.le]
    congr 2
    push_cast
    ring
  rw [hx,hy]
  field_simp

theorem normal_decay (h : RegularLaw σ) (hm : LimitMixing σ) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ t : ℝ, 0 < t → ∀ r : ℝ, 1 ≤ r →
      ∀ a b : ℝ, r*t < |a-b| →
      |covariance (normal σ t a ^ 2) (normal σ t b ^ 2) (σ : Measure Line)| ≤ C * r^(-η) := by
  obtain ⟨A,hA,ha⟩ := h.normal_bound
  obtain ⟨B,η,hB,hη,hb⟩ := hm
  refine ⟨4*(A^6+B),η/3,by positivity,by positivity,?_⟩
  intro t ht r hr a b hab
  have hH := one_le_rpow hr (by positivity : 0 ≤ η/6)
  have hp := zero_lt_one.trans_le hH
  have hs := Response.square_test hp (ℓ := 1) (by simpa)
  have he := hb _ ht _ hr _ _ hab _ hs.bounded (test hH)
  exact (Response.square_covariance (ha _ ht a) (ha _ ht b) hp he).trans_eq
    (truncation hr A B η)

def square (t a : ℝ) := gap a (a+t)^2

theorem covariance_normal (h : RegularLaw σ) {t : ℝ} (ht : 0 < t) (a b : ℝ) :
    covariance (square t a) (square t b) (σ : Measure Line) =
      size σ t ^ 4 * covariance (normal σ t a ^ 2) (normal σ t b ^ 2) (σ : Measure Line) := by
  have he (x : ℝ) : square t x = (size σ t ^ 2) • (normal σ t x ^ 2) := by
    funext f
    have := h.positive ht
    simp only [Pi.smul_apply,smul_eq_mul,square,Pi.pow_apply,normal]
    field_simp
  rw [he,he,covariance_smul_left,covariance_smul_right]
  ring


theorem square_bounds (h : RegularLaw σ) (ht : MeanTest σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → ∀ a,
      Response.NormBound (σ : Measure Line) (square t a) 2 (C*t) := by
  obtain ⟨C,hC,hc⟩ := ht.normalized h
  refine ⟨C^2,by positivity,fun t hp a => ?_⟩
  have hh := ((hc a (a+t) (by linarith)).down (q := 4) (by norm_num)).sq
  rw [add_sub_cancel_left,mul_pow,sq_sqrt hp.le] at hh
  exact hh

theorem square_decay (h : RegularLaw σ) (ht : MeanTest σ) (hm : LimitMixing σ) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ t : ℝ, 0 < t → ∀ r : ℝ, 1 ≤ r →
      ∀ a b : ℝ, r*t < |a-b| →
      |covariance (square t a) (square t b) (σ : Measure Line)| ≤ C*t^2*r^(-η) := by
  obtain ⟨C,η,hC,hη,hc⟩ := normal_decay h hm
  have hD := h.second_pos (by norm_num : (0:ℝ) < 1)
  refine ⟨C * second σ 1^2,η,by positivity,hη,?_⟩
  intro t hp r hr a b hab
  have hb : size σ t ^ 4 ≤ second σ 1 ^ 2 * t ^ 2 := by
    have hs := h.size_sq t
    rw [ht.second h,abs_of_pos hp] at hs
    rw [show 4 = 2*2 by rfl,pow_mul,← mul_pow]
    exact pow_le_pow_left₀ (sq_nonneg _) hs _
  rw [covariance_normal h hp,abs_mul,abs_of_nonneg (by positivity : 0 ≤ size σ t ^ 4)]
  exact (mul_le_mul hb (hc t hp r hr a b hab) (abs_nonneg _) (by positivity)).trans_eq
    (by ring)

end
end KPZ.Mixing
