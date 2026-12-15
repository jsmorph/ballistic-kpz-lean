module

public import KPZ.ReferenceCompact.Orientation
public import KPZ.ReferenceCompact.StationaryTail

@[expose] public section

namespace KPZ.ReferenceCompact

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability Reference ReferenceSpatial ReferenceShape Set Comparison.Endpoint
open Response (walk)

variable {i j k l : ℤ} {n m r s t : ℕ} {a b c d p q u v x y A B C D K M R : ℝ}
  {z z' : Environment}
variable {α β : Rate} {w : State}

/-- The scale X has units of height. -/
structure Window (K X : ℝ) (m : ℕ) (j : ℤ) : Prop where
  big : 1 ≤ K
  unit : 1 ≤ X
  long : X^3 ≤ K*m
  short : (m:ℝ) ≤ K*X^3
  close : |(j:ℝ)-m/2| ≤ K*X^2
  bulk : |(j:ℝ)-m/2| ≤ m/10

namespace Window
variable {X : ℝ} (h : Window K X m j)

include h in
theorem positive : 0 < m := by
  by_contra! he
  have hx : 0 < X := zero_lt_one.trans_le h.unit
  have h₀ := h.long
  rw [Nat.eq_zero_of_le_zero he,Nat.cast_zero,mul_zero] at h₀
  exact (not_lt_of_ge h₀) (by positivity)

include h in
theorem feasible : j ∈ Icc 0 (m:ℤ) := by
  have he := abs_le.mp h.bulk
  have ha : 0 ≤ (j:ℝ) := by linarith
  have hb : (j:ℝ) ≤ m := by linarith
  exact ⟨by exact_mod_cast ha,by exact_mod_cast hb⟩

include h in
theorem drift (d₀ : Direction m j) : |d₀.rate.val-1/2| ≤ K^2/X := by
  have hx := zero_lt_one.trans_le h.unit
  have hk := zero_lt_one.trans_le h.big
  have hm : (0:ℝ) < m := by exact_mod_cast h.positive
  apply (bias_le d₀ h.positive).trans
  apply (div_le_div_of_nonneg_right h.close hm.le).trans
  rw [div_le_div_iff₀ hm hx]
  linarith only [mul_le_mul_of_nonneg_left h.long hk.le]

include h in
theorem orientation (hu : 1 ≤ u) (hs : K*u/X ≤ 1/4096) :
    ∃ T : Tilt m j, T.step = K*u/X ∧ T.error ≤ exp (-u) ∧ T.budget ≤ K^3*u^2*X := by
  have hx := zero_lt_one.trans_le h.unit
  have hk := zero_lt_one.trans_le h.big
  have hv := zero_lt_one.trans_le hu
  obtain ⟨d₀⟩ := direction h.positive h.bulk
  let T : Tilt m j := ⟨d₀,K*u/X,by positivity,hs⟩
  refine ⟨T,rfl,?_,?_⟩
  · unfold Tilt.error
    rw [exp_le_exp,neg_le_neg_iff]
    change u ≤ (m:ℝ)*(K*u/X)^3
    rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
    calc
      _ ≤ u*(K*m) := mul_le_mul_of_nonneg_left h.long hv.le
      _ ≤ _ := by
        rw [show u*(K*m) = m*(K*u) by ring]
        exact mul_le_mul_of_nonneg_left (le_self_pow₀
          (one_le_mul_of_one_le_of_one_le h.big hu) (by decide)) (by positivity)
  change (m:ℝ)*(K*u/X)^2 ≤ _
  apply (mul_le_mul_of_nonneg_right h.short (sq_nonneg _)).trans
  exact le_of_eq (by field_simp)

include h in
theorem near
    (hD : 1 ≤ D) (hD' : D ≤ K*X) (hu : 1 ≤ u) {T : Tilt m j}
    (hs : T.step = K*u/X) (p : ℝ) (hp : |p| ≤ 16) :
    Near D (17*K^3*u) (T.shifted p (by linarith)) := by
  have hx := zero_lt_one.trans_le h.unit
  have hk := zero_lt_one.trans_le h.big
  have hv := zero_lt_one.trans_le hu
  have hd := zero_lt_one.trans_le hD
  refine ⟨T.shifted_bulk p (by linarith),?_⟩
  have he := T.shifted_abs p (by linarith) hp
  rw [hs] at he
  apply (abs_sub_le _ T.rate.val _).trans
  apply (add_le_add he (h.drift T.toDirection)).trans
  calc
    _ ≤ 17*K^2*u/X := by
      field_simp
      nlinarith only [h.big,hu,mul_le_mul_of_nonneg_left hu hk.le,
        mul_le_mul_of_nonneg_right h.big hv.le]
    _ = 17*K^3*u/(K*X) := by field_simp
    _ ≤ _ := by gcongr

end Window

end
end KPZ.ReferenceCompact
