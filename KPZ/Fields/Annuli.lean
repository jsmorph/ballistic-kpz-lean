module

public import KPZ.Fields.Escape

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Equilibrium Intervals Real

variable {ρ : ProbabilityMeasure Profile} {t : ℝ≥0} {R a η : ℝ}

theorem union_real_bound {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {μ : Measure Ω} [IsFiniteMeasure μ] {F : ι → Set Ω} {b : ι → ℝ}
    (hb : ∀ i, 0 ≤ b i) (hs : Summable b) (h : ∀ i, μ.real (F i) ≤ b i) :
    μ.real (⋃ i, F i) ≤ ∑' i, b i := by
  rw [← ENNReal.ofReal_le_ofReal_iff (tsum_nonneg hb),
    ofReal_measureReal,ENNReal.ofReal_tsum_of_nonneg hb hs]
  apply (measure_iUnion_le _).trans
  apply tsum_le_tsum
  intro i
  exact (ofReal_measureReal (measure_ne_top μ (F i))).ge.trans (ENNReal.ofReal_le_ofReal (h i))

theorem dyadic_annulus {r : ℝ} (hR : 0 < R) (hr : R < r) :
    ∃ n : ℕ, R*2^n < r ∧ r ≤ 2*(R*2^n) := by
  have hh := (one_lt_div hR).mpr hr
  obtain ⟨n,h₁,h₂⟩ := exists_nat_pow_near hh.le (by norm_num : (1:ℝ) < 2)
  rw [le_div_iff₀ hR] at h₁
  rw [div_lt_iff₀ hR,pow_succ] at h₂
  rcases h₁.lt_or_eq with hn|hn
  · exact ⟨n,by linarith,by linarith⟩
  cases n with
  | zero => simp at hn; exact (hr.ne hn).elim
  | succ n =>
    rw [pow_succ] at hn
    exact ⟨n,by linarith [show 0 < R*2^n by positivity],by linarith⟩

def HighAnnulus (t : ℝ≥0) (a η R : ℝ) : Set Trajectory :=
  {ξ | a * R^(1+η) * beta t ≤ maxIncrement (-t) t (2*R*maxSpeed) ξ}

private theorem annulus_estimate (hπ : StationarySlopes ρ) (hk : LocalKernel 0.99)
    (ha : 0 < a) (η : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ≥0, 1 ≤ t → ∀ R : ℝ, 1 ≤ R →
      (joint hπ).real (HighAnnulus t a η R) ≤ C/R^η := by
  obtain ⟨C,hC,h⟩ := mean_window hπ hk
  have hv := maxSpeed_pos
  refine ⟨C*(2*maxSpeed+1)/a,by positivity,?_⟩
  intro t ht R hR
  have hR' := zero_lt_one.trans_le hR
  have hb := beta_pos t
  have hh := mul_meas_ge_le_integral_of_nonneg
    (f := maxIncrement (-(t:ℝ)) t (2*R*maxSpeed))
    (Eventually.of_forall fun _ => excursion_nonneg _ _)
    (maxIncrement_integrable hπ (-(t:ℝ)) t (2*R*maxSpeed)) (a * R^(1+η) * beta t)
  rw [maxIncrement_mean] at hh
  apply le_of_mul_le_mul_left _ (show 0 < a * R^(1+η) * beta t by positivity)
  apply hh.trans
  apply (h t ht _ (by positivity)).trans
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR hC.le) hb.le
  rw [rpow_add hR',rpow_one]
  field_simp
  linarith only [h₁,hR]

theorem annulus_sum (hπ : StationarySlopes ρ) (hk : LocalKernel 0.99)
    (ha : 0 < a) (hη : 0 < η) :
    ∃ D : ℝ, 0 < D ∧ ∀ t : ℝ≥0, 1 ≤ t → ∀ R : ℝ, 1 ≤ R →
      (joint hπ).real (⋃ n : ℕ, HighAnnulus t a η (R*2^n)) ≤ D/R^η := by
  obtain ⟨C,hC,h⟩ := annulus_estimate hπ hk ha η
  let q := ((2:ℝ)^η)⁻¹
  have hq : 0 < q := by unfold q; positivity
  have hq' : q < 1 := inv_lt_one_of_one_lt₀
    (one_lt_rpow (by norm_num) hη)
  have hq₀ := sub_pos.mpr hq'
  refine ⟨C*(1-q)⁻¹,by positivity,?_⟩
  intro t ht R hR
  have hR' := zero_lt_one.trans_le hR
  have hh (n : ℕ) : (joint hπ).real (HighAnnulus t a η (R*2^n)) ≤ C/R^η * q^n := by
    apply (h t ht _ (one_le_mul_of_one_le_of_one_le hR (one_le_pow₀ (by norm_num)))).trans_eq
    unfold q
    rw [mul_rpow hR'.le (by positivity),← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
      mul_comm (n:ℝ),rpow_mul_natCast (by norm_num),inv_pow,div_mul_eq_div_div,
      div_eq_mul_inv (C/R^η)]
  apply (union_real_bound (fun n => by positivity)
    ((summable_geometric_of_lt_one hq.le hq').mul_left (C/R^η)) hh).trans_eq
  rw [tsum_mul_left,tsum_geometric_of_lt_one hq.le hq']
  ring

end
end KPZ.Fields
