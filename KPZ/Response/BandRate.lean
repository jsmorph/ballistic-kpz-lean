module

public import KPZ.Response.BandEvent
public import KPZ.Response.BandExcess

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Band

open Calibration

variable {C p K a b D r : ℝ} {s : ℝ≥0}

private theorem choice (hC : 1 ≤ C) (hp : 1 ≤ p) (hK : 1 ≤ K) (a : ℝ) :
    ∃ (r : ℝ) (R : ℕ), 1 ≤ r ∧ a+1 ≤ r/2 ∧ K*r^p ≤ R ∧
      (2*((2*R+2:ℕ):ℝ)+1)*(C*exp (-r)*exp (r/2) + 2*exp (-(r/2))) ≤ 1 := by
  let F := (4*K+9)*(C+2)
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p _ (by norm_num : (0:ℝ)<1/2)).const_mul F
  rw [mul_zero] at he
  obtain ⟨r,hr,ht,hh⟩ := ((eventually_ge_atTop 1).and
    ((eventually_ge_atTop (2*(a+1))).and (he.eventually_lt_const zero_lt_one))).exists
  have hr' := zero_lt_one.trans_le hr
  have hk := zero_lt_one.trans_le hK
  have hc := zero_lt_one.trans_le hC
  let R := ⌈K*r^p⌉₊
  refine ⟨r,R,hr,by linarith,Nat.le_ceil _,?_⟩
  have hR : (R:ℝ) < K*r^p + 1 := Nat.ceil_lt_add_one (by positivity)
  have h₁ : (2*((2*R+2:ℕ):ℝ)+1) ≤ (4*K+9)*r^p := by
    push_cast
    linarith [one_le_rpow hr (zero_le_one.trans hp)]
  apply le_trans (mul_le_mul_of_nonneg_right h₁ (by positivity))
  rw [mul_assoc C,← exp_add,show -r+r/2 = -(r/2) by ring]
  apply le_trans _ hh.le
  unfold F
  rw [show -(1/2:ℝ)*r = -(r/2) by ring]
  exact le_of_eq (by ring)

private theorem prefactor (hD : 0 ≤ D) (hb : a+1 ≤ b) :
    ∀ᶠ k : ℕ in atTop, ((k:ℝ)+1) * (2*(⌈D*k⌉₊:ℝ)+5) * exp (-(b*k)) ≤ exp (-(a*k)) := by
  have he := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).const_mul
    (2*(2*D+7))).comp tendsto_natCast_atTop_atTop
  rw [mul_zero] at he
  filter_upwards [eventually_ge_atTop 1,he.eventually_lt_const zero_lt_one] with k hk hh
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have h₁ : ((k:ℝ)+1)*(2*(⌈D*k⌉₊:ℝ)+5) ≤ 2*(2*D+7)*(k:ℝ)^2 := by
    have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ D*(k:ℝ))
    rw [show 2*(2*D+7)*(k:ℝ)^2 = (2*k)*((2*D+7)*k) by ring]
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have h₂ : exp (-(b*k)) ≤ exp (-(k:ℝ)) * exp (-(a*k)) := by
    rw [← exp_add,exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) k)]
  refine (mul_le_mul h₁ h₂ (exp_pos _).le (by positivity)).trans ?_
  rw [← mul_assoc, mul_assoc (2*(2*D+7))]
  exact mul_le_of_le_one_left (exp_pos _).le hh.le

theorem excess_rate (ha : 0 < a) :
    ∃ (F : ℝ) (R : ℕ), 1 ≤ F ∧ 1 ≤ R ∧ ∀ D : ℝ, 0 ≤ D →
      ∀ᶠ k : ℕ in atTop, ∀ s : ℝ≥0, 1 ≤ s → 1 ≤ beta s → 1 ≤ spatialWidth s →
      ∀ (u : ℝ) (S : Set ℝ), S.Countable → (∀ i, row u s i ∈ S) →
      ∀ (c : ℤ) (E : Box), (∀ x ∈ E, |(x:ℝ)-c| ≤ D*k*spatialWidth s) →
      law.real (excess S E u s (F*beta s) (spatialWidth s) R k) ≤ exp (-(a*k)) := by
  obtain ⟨C,p,K,hC,hp,hK,h⟩ := events_bound
  obtain ⟨r,R,hr,hb,hR,hf⟩ := choice hC hp hK a
  let F := 2*C*r^p
  have hr' := one_le_rpow hr (zero_le_one.trans hp)
  have hF : 1 ≤ F := one_le_mul_of_one_le_of_one_le (by linarith) hr'
  have hR' : 1 ≤ (R:ℝ) := (one_le_mul_of_one_le_of_one_le hK hr').trans hR
  have hc := zero_lt_one.trans_le hC
  refine ⟨F,R,hF,by exact_mod_cast hR',fun D hD => ?_⟩
  filter_upwards [prefactor hD hb] with k hk s hs hβ hw u S hS hu c E he
  have he' (x) (hx : x ∈ E) : |(x:ℝ)-c| ≤ ⌈D*k⌉₊*spatialWidth s :=
    (he x hx).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (zero_le_one.trans hw))
  exact (excess_bound hS hu s.coe_nonneg (one_le_mul_of_one_le_of_one_le hF hβ)
    (zero_lt_one.trans_le hw) (one_le_mul_of_one_le_of_one_le hR' hw) he' (by linarith)
    (by positivity) hf (h r hr R hR s hs hw _ (cuts_countable hS) u) k).trans hk

end Band

end Coordinates

end Response

end
end KPZ
