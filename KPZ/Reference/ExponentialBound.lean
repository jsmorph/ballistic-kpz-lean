module

public import KPZ.Reference.Slope
public import KPZ.Reference.Kernel

@[expose] public section

namespace KPZ.Reference

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability

variable {a b c : Rate} {m : ℕ} {j : ℤ} {s K : ℝ}

theorem centered_cost (hj : 0 ≤ j) (hK : 0 ≤ K) (hs : 0 < s)
    (hab : b.val-a.val = s)
    (h₁ : tangent m j a.val ≤ K) (h₂ : tangent m j b.val ≤ K) :
    weight s (-(2*m)) * ENNReal.ofReal (rainsFactor a b m j) ≤
      ENNReal.ofReal (exp (s*K)) := by
  have hu := cost_bound hj hK (sub_pos.mp (hab.trans_gt hs)) h₁ h₂
  rw [hab] at hu
  have he := exp_le_exp.mpr hu
  rw [exp_sub,exp_log (rainsFactor_pos _ _ _ _)] at he
  rw [weight,← ENNReal.ofReal_mul (exp_pos _).le,mul_neg,exp_neg,mul_comm,← div_eq_mul_inv]
  exact ENNReal.ofReal_le_ofReal he

theorem height_bound (hj : 0 ≤ j) (hK : 0 ≤ K) (hs : 0 < s)
    (hab : b.val-a.val = s) (hbc : c.val-b.val = s)
    (h₁ : tangent m j a.val ≤ K) (h₂ : tangent m j b.val ≤ K)
    (h₃ : tangent m j c.val ≤ K) :
    (∫⁻ w, weight s (height m w j) ∂process b) ≤ ENNReal.ofReal (2*exp (s*K)) := by
  have h := process_transform hs.le hab hbc m hj
  have hu := mul_le_mul_right h (weight s (-(2*m)))
  rw [← lintegral_const_mul' _ _ (show weight s (-(2*m)) ≠ ∞ from ENNReal.ofReal_ne_top),
    ENNReal.ofReal_add (rainsFactor_pos _ _ _ _).le (rainsFactor_pos _ _ _ _).le,mul_add] at hu
  simp_rw [← weight_add,show ∀ x y : ℝ, -y+(x+y) = x from fun x y => by ring] at hu
  rw [two_mul,ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le]
  exact hu.trans (add_le_add (centered_cost hj hK hs hab h₁ h₂)
    (centered_cost hj hK hs hbc h₂ h₃))

variable {p h y : ℝ} {n : ℕ}

theorem tangent_eq (h y : ℝ) (hn : 0 < n) (hr : (rate p n).val = 1/2+p/(4*n)) :
    tangent (2*half h n : ℕ) (half h n + site y n : ℤ) (rate p n).val / (2*n) =
      predicted p h y n := by
  have ha : 0 < (rate p n).val := (rate p n).property.1
  have hb := sub_pos.mpr (rate p n).property.2
  obtain ⟨hc,hp⟩ := rate_id hn hr
  unfold predicted tangent
  rw [← hc]
  push_cast
  generalize (rate p n).val = q at ha hb hp ⊢
  rw [← hp]
  field_simp
  ring

theorem stationary_bound (hn : 0 < n) (hj : 0 ≤ (half h n + site y n : ℤ)) (hK : 0 ≤ K)
    (ha : (rate (p-2) n).val = 1/2+(p-2)/(4*n))
    (hb : (rate p n).val = 1/2+p/(4*n))
    (hc : (rate (p+2) n).val = 1/2+(p+2)/(4*n))
    (ha' : predicted (p-2) h y n ≤ K) (hb' : predicted p h y n ≤ K)
    (hc' : predicted (p+2) h y n ≤ K) :
    (∫⁻ w, ENNReal.ofReal (exp (scaledOutput h y n w)) ∂process (rate p n)) ≤
      ENNReal.ofReal (2*exp K) := by
  have hs : (0:ℝ) < 2*n := by positivity
  rw [← tangent_eq h y hn ha,div_le_iff₀ hs] at ha'
  rw [← tangent_eq h y hn hb,div_le_iff₀ hs] at hb'
  rw [← tangent_eq h y hn hc,div_le_iff₀ hs] at hc'
  have hab : (rate p n).val-(rate (p-2) n).val = (2*(n:ℝ))⁻¹ := by
    rw [ha,hb]; field_simp; ring
  have hbc : (rate (p+2) n).val-(rate p n).val = (2*(n:ℝ))⁻¹ := by
    rw [hb,hc]; field_simp; ring
  have hu := height_bound hj (by positivity) (inv_pos.mpr hs) hab hbc ha' hb' hc'
  rw [mul_left_comm,inv_mul_cancel₀ hs.ne',mul_one] at hu
  simpa only [weight,scaledOutput,div_eq_inv_mul] using hu

end
end KPZ.Reference
