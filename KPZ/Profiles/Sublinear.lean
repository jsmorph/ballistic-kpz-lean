module

public import KPZ.Profiles.Supremum
public import KPZ.Mixing.Rates
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

@[expose] public section

namespace KPZ.Profiles

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Equilibrium Fields Intervals Response
variable {ρ : ProbabilityMeasure Profile} {s t : ℝ≥0} {m n k : ℕ}
  {x y j : ℤ} {a b c₀ C A D R L p q η ε δ u v : ℝ}

open Interpolation Set
open KPZDirectedLandscape KPZDirectedLandscape.FieldProbability
variable {α d h l r u₁ u₂ : ℝ} {i : ℤ} {p₀ : ℝ≥0∞} {κ : ℕ → ℕ} {ν : FieldLaw}

open scoped Intrinsic
variable {σ : LineLaw} {A₀ W₀ : Curve} {τ : Time}

theorem enlarge (hR : 1 ≤ R) (hw : 1 ≤ spatialWidth t) :
    ∃ s : ℝ≥0, t ≤ s ∧ spatialWidth s = R*spatialWidth t := by
  have hw' := le_mul_of_one_le_left (zero_le_one.trans hw) hR
  obtain ⟨s,hs,he⟩ := Mixing.time_of_width (hw.trans hw')
  rcases le_total t s with h|h
  · exact ⟨s,h,he⟩
  exact ⟨t,le_rfl,le_antisymm hw' (he ▸ spatialWidth_mono (zero_lt_one.trans_le hs) h)⟩

theorem sublinear_max (hρ : StationarySlopes ρ) (hp : 1 ≤ p₀) (hp' : p₀ ≠ ∞) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ {κ : ℕ → ℕ} {A₀ W₀ : Curve} {σ : LineLaw} {ν : FieldLaw},
      Converges ρ κ A₀ W₀ σ ν → ∀ R : ℝ, 1 ≤ R →
      NormBound (σ : Measure Line) (maximum R) p₀ (C*R^(-η)*R) := by
  obtain ⟨C,η,hC,hη,h⟩ := Mixing.rate
  obtain ⟨D,hD,hd⟩ := max_bounds hρ one_le_two hp hp'
  refine ⟨D*C,η,by positivity,hη,fun {κ A₀ W₀ σ ν} hl R hR => ?_⟩
  have hR' := zero_lt_one.trans_le hR
  apply norm_limit hl.profile (continuous_maximum _) hp hp' (by positivity)
  filter_upwards [hl.positive,hl.width_large.eventually_ge_atTop 1] with j hn hw
  let n := κ j
  have hn' : (1:ℝ≥0) ≤ n := by exact_mod_cast hn
  have hw' := spatialWidth_pos (Nat.cast_pos.mpr hn)
  obtain ⟨s,hns,hs⟩ := enlarge hR hw
  have hr := h n s hn' hns
  rw [hs,show spatialWidth n/(R*spatialWidth n) = R⁻¹ by
    rw [mul_comm,← div_div,div_self hw'.ne',one_div],inv_rpow hR'.le,← rpow_neg hR'.le,
    ← div_eq_mul_inv,div_le_iff₀ hR'] at hr
  have he := hd n hn s (hn'.trans hns) R hR'.le (by
    rw [hs]
    linarith only [show 1 ≤ R*spatialWidth n from one_le_mul_of_one_le_of_one_le hR hw])
  rw [lineLaw_eq,eLpNorm_map_measure (continuous_maximum _).measurable.aestronglyMeasurable
    (measurable_scaled _).aemeasurable]
  refine (ENNReal.le_ofReal_iff_toReal_le he.finite.eLpNorm_ne_top (by positivity)).mpr ?_
  rw [toReal_eLpNorm]
  exact he.bound.trans ((mul_le_mul_of_nonneg_left hr hD.le).trans_eq (by ring))

theorem dyadic (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν)
    (hε : 0 < ε) :
    ∀ᵐ f ∂(σ : Measure Line), ∀ᶠ n : ℕ in atTop, maximum (2^n) f ≤ ε*2^n := by
  obtain ⟨C,η,hC,hη,h⟩ := sublinear_max hρ (le_refl 1) (by norm_num)
  let E (n : ℕ) := {f | ε*2^n ≤ maximum (2^n) f}
  have he (n : ℕ) :
      (σ : Measure Line) (E n) ≤ ENNReal.ofReal ((C/ε)*((2:ℝ)^(-η))^n) := by
    have hb := h hl (2^n) (one_le_pow₀ one_le_two)
    have hu := (mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall (maximum_nonneg _)) (hb.finite.integrable le_rfl) (ε*2^n)).trans
      ((le_abs_self _).trans (hb.mean le_rfl))
    apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).mpr
    rw [← rpow_mul_natCast (by norm_num),mul_comm (-η),rpow_natCast_mul (by norm_num)]
    apply le_of_mul_le_mul_left _ (show 0 < ε*2^n by positivity)
    exact hu.trans_eq (by field_simp)
  have hs := (summable_geometric_of_lt_one (by positivity : (0:ℝ) ≤ 2^(-η))
    (rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hη))).mul_left (C/ε)
  have ht : ∑' n, (σ : Measure Line) (E n) ≠ ∞ :=
    ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (tsum_le_tsum he)
  filter_upwards [ae_eventually_notMem ht] with f hf
  exact hf.mono fun _ hn => (lt_of_not_ge hn).le

def Sublinear (f : Line) := ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
  ∀ x : ℝ, |f x| ≤ C + ε*|x|

theorem sublinear (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν) :
    ∀ᵐ f ∂(σ : Measure Line), Sublinear f := by
  filter_upwards [ae_all_iff.mpr (fun n : ℕ => dyadic hρ hl
    (show 0 < 1/((n:ℝ)+1) by positivity))] with f hf
  intro ε hε
  obtain ⟨n,hn⟩ := exists_nat_gt (2/ε)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hf n)
  refine ⟨maximum (2^N) f,maximum_nonneg _ _,fun x => ?_⟩
  rcases le_total |x| (2^N) with hx|hx
  · exact (le_maximum f hx).trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨m,h₁,h₂⟩ := exists_nat_pow_near ((one_le_pow₀ one_le_two).trans hx)
    (by norm_num : (1:ℝ)<2)
  have hm : N ≤ m+1 := le_of_not_gt fun h =>
    (hx.trans_lt h₂).not_ge (pow_le_pow_right₀ one_le_two h.le)
  refine (le_maximum f h₂.le).trans ((hN _ hm).trans
    (le_add_of_nonneg_left (maximum_nonneg _ _) |>.trans' ?_))
  rw [pow_succ,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have h₃ := mul_le_mul_of_nonneg_left h₁ hε.le
  have h₄ := mul_le_mul_of_nonneg_right ((div_lt_iff₀ hε).mp hn).le (abs_nonneg x)
  nlinarith only [h₁,h₃,h₄,mul_nonneg hε.le (abs_nonneg x)]

end
end KPZ.Profiles
