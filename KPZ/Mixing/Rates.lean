module

public import KPZ.Gain.Theorem
public import KPZ.Profiles.Lower

@[expose] public section

namespace KPZ.Mixing

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields Equilibrium Real

variable {s r : ℝ≥0} {A C p q η a w : ℝ}

theorem width_time (hx : 1 ≤ w) (hs : 1 ≤ s) (hw : w ≤ spatialWidth s) :
    ∃ r : ℝ≥0, 1 ≤ r ∧ r ≤ s ∧ spatialWidth r = w := by
  have h : ContinuousOn spatialWidth (Set.Icc 1 s) :=
    fun t ht => (spatialWidth_continuous (zero_lt_one.trans_le ht.1)).continuousWithinAt
  have h₁ : spatialWidth 1 ≤ w := (spatialWidth_le _).trans (by simpa)
  obtain ⟨r,⟨hr,hrs⟩,he⟩ := intermediate_value_Icc hs h ⟨h₁,hw⟩
  exact ⟨r,hr,hrs,he⟩

theorem time_of_width (hx : 1 ≤ w) : ∃ s : ℝ≥0, 1 ≤ s ∧ spatialWidth s = w := by
  obtain ⟨t,ht,hw⟩ := ((eventually_ge_atTop (1:ℝ≥0)).and
    ((spatialWidth_tendsto beta_growth).eventually_ge_atTop w)).exists
  obtain ⟨s,hs,_,he⟩ := width_time hx ht hw
  exact ⟨s,hs,he⟩

private theorem price_bound (hr : 1 ≤ r) (hrs : r ≤ s) (ha : 0 < a)
    (h : beta s / beta r ≤ A * ((s:ℝ)/r)^(1/2-a)) (hA : 0 < A) :
    (beta s/(s:ℝ)) / (beta r/(r:ℝ)) ≤ A * (spatialWidth r/spatialWidth s)^(1/2:ℝ) := by
  have hr₀ := zero_lt_one.trans_le hr
  have hr' := NNReal.coe_pos.mpr hr₀
  have hs := NNReal.coe_pos.mpr (hr₀.trans_le hrs)
  have h₁ : 1 ≤ (s:ℝ)/r := (one_le_div hr').mpr hrs
  have h₂ := h.trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le h₁ (sub_le_self _ ha.le)) hA.le)
  calc
    _ = beta s/beta r * ((r:ℝ)/s) := by rw [div_div_div_comm,div_eq_mul_inv _ ((s:ℝ)/r),inv_div]
    _ ≤ A * ((s:ℝ)/r)^(1/2:ℝ) * ((r:ℝ)/s) :=
      mul_le_mul_of_nonneg_right h₂ (by positivity)
    _ = A * ((r:ℝ)/s)^(1/2:ℝ) := by
      rw [mul_assoc,← inv_div (r:ℝ) s,inv_rpow (by positivity),← rpow_neg (by positivity)]
      conv_lhs => rhs; rhs; rw [← rpow_one ((r:ℝ)/s)]
      rw [← rpow_add (by positivity)]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity)
      (spatialWidth_ratio hr₀ hrs).1 (by norm_num)) hA.le

private theorem angle_rate :
    ∃ c e : ℝ, 0 < c ∧ 0 < e ∧ ∀ p q : ℝ, 0 < p → p ≤ q →
      c * (p/q)^(1-e) ≤ width p/width q := by
  obtain ⟨e,c,C,he,hc,_,h⟩ := angular_powers
  refine ⟨min c 1,min e 1,lt_min hc zero_lt_one,lt_min he zero_lt_one,fun p q hp hpq => ?_⟩
  have hq := hp.trans_le hpq
  rcases le_or_gt p (loss 1) with hp' | hp'
  swap
  · rw [width_one hp'.le,width_one (hp'.le.trans hpq),div_one]
    exact (mul_le_of_le_one_left (by positivity) (min_le_right _ _)).trans
      (rpow_le_one (by positivity) ((div_le_one hq).mpr hpq)
        (sub_nonneg.mpr (min_le_right _ _)))
  apply le_trans (mul_le_mul_of_nonneg_right (min_le_left c 1) (by positivity))
  let b := min q (loss 1)
  have hpb : p ≤ b := le_min hpq hp'
  have hb := hp.trans_le hpb
  have hbq : b ≤ q := min_le_left _ _
  have hw : width b = width q := by
    unfold b
    rcases le_total q (loss 1) with hq' | hq'
    · rw [min_eq_left hq']
    rw [min_eq_right hq',width_one hq',width_one le_rfl]
  rw [← hw]
  apply le_trans _ (h _ _ hp hpb (min_le_right _ _)).1
  apply mul_le_mul_of_nonneg_left _ hc.le
  apply le_trans _ (rpow_le_rpow_of_exponent_ge (div_pos hp hb)
    ((div_le_one hb).mpr hpb) (sub_le_sub_left (min_le_left e 1) _))
  exact rpow_le_rpow (by positivity)
    (div_le_div_of_nonneg_left hp.le hb hbq) (sub_nonneg.mpr (min_le_right _ _))


theorem rate :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ r s : ℝ≥0, 1 ≤ r → r ≤ s →
      beta s / beta r * (spatialWidth r / spatialWidth s) ≤
        C * (spatialWidth r / spatialWidth s)^η := by
  obtain ⟨c,e,hc,he,ha⟩ := angle_rate
  obtain ⟨A,a,hA,hα,hb⟩ := beta_upper_growth
  refine ⟨A^e/c,1/2*e,by positivity,by positivity,?_⟩
  intro r s hr hrs
  have hr₀ := zero_lt_one.trans_le hr
  have hs₀ := hr₀.trans_le hrs
  have hr' := NNReal.coe_pos.mpr hr₀
  have hs' := NNReal.coe_pos.mpr hs₀
  have hw := spatialWidth_pos hr₀
  have hw' := spatialWidth_pos hs₀
  have hx := angularWidth_pos hr₀
  have hx' := angularWidth_pos hs₀
  let z := (beta s/(s:ℝ)) / (beta r/(r:ℝ))
  have hz : 0 < z := div_pos (beta_div_pos hs₀) (beta_div_pos hr₀)
  have h : c*z^(1-e) ≤ angularWidth s / angularWidth r :=
    ha _ _ (beta_div_pos hs₀) (beta_div_antitone hr₀ hrs)
  have h' := price_bound hr hrs hα (hb _ _ hr hrs) hA
  have ht := rpow_le_rpow hz.le h' he.le
  rw [mul_rpow hA.le (by positivity),← rpow_mul (by positivity)] at ht
  calc
    _ = z / (angularWidth s / angularWidth r) := by
      unfold z spatialWidth
      have := beta_pos r
      field_simp
    _ ≤ z / (c*z^(1-e)) := div_le_div_of_nonneg_left hz.le (by positivity) h
    _ = z^e/c := by
      rw [div_eq_div_iff (by positivity) hc.ne',mul_comm (z^e),mul_assoc,
        ← rpow_add hz,show 1-e+e = 1 by ring,rpow_one,mul_comm]
    _ ≤ _ := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right ht hc.le


variable {ρ : ProbabilityMeasure Profile} {m : ℕ}

theorem c_pos (hρ : StationarySlopes ρ) (hm : 0 < m) : 0 < Profiles.c ρ m := by
  obtain ⟨c,hc,h⟩ := Profiles.lower hρ beta_upper_growth
  obtain ⟨s,hs,he⟩ := time_of_width (show (1:ℝ) ≤ m by exact_mod_cast hm)
  exact (mul_pos hc (beta_pos s)).trans_le (h s hs m hm (by linarith) (by linarith))

theorem normalized_rate (hρ : StationarySlopes ρ) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ s : ℝ≥0, 1 ≤ s → ∀ m : ℕ, 0 < m → (m:ℝ) ≤ spatialWidth s →
      (m:ℝ)*(beta s/spatialWidth s)/Profiles.c ρ m ≤ C * ((m:ℝ)/spatialWidth s)^η := by
  obtain ⟨c,hc,h⟩ := Profiles.lower hρ beta_upper_growth
  obtain ⟨A,e,hA,he,ha⟩ := rate
  refine ⟨A/c,e,by positivity,he,?_⟩
  intro s hs m hm hw
  obtain ⟨r,hr,hrs,he⟩ := width_time (by exact_mod_cast hm) hs hw
  have h₁ := h r hr m hm (by linarith) (by linarith)
  have h₂ := ha r s hr hrs
  rw [he] at h₂
  have h₃ := beta_pos r
  have h₄ := beta_pos s
  have h₅ := spatialWidth_pos (zero_lt_one.trans_le hs)
  calc
    _ ≤ (m:ℝ)*(beta s/spatialWidth s)/(c*beta r) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) h₁
    _ = (beta s/beta r * ((m:ℝ)/spatialWidth s))/c := by field_simp
    _ ≤ _ := by rw [div_mul_eq_mul_div A]; exact div_le_div_of_nonneg_right h₂ hc.le

end
end KPZ.Mixing
