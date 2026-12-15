module

public import KPZ.Brownian.Short
public import KPZ.Response.FromFlatStep

@[expose] public section

namespace KPZ.Brownian

open MeasureTheory ProbabilityTheory Filter Topology Real
open Profiles
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields Equilibrium Response

variable {ρ : ProbabilityMeasure Profile} {t : ℝ≥0} {ζ : ℝ} {n : ℕ}

abbrev varianceAt (ρ : ProbabilityMeasure Profile) (m : ℕ) :=
  spatialMoment (stationaryLaw ρ) m

theorem nonneg (ρ : ProbabilityMeasure Profile) (m : ℕ) :
    0 ≤ varianceAt ρ m := integral_nonneg fun _ => sq_nonneg _

theorem walk_two (hρ : StationarySlopes ρ) (i : ℤ) :
    MemLp (walk i) 2 (stationaryLaw ρ) := by
  obtain ⟨C,_,h⟩ := stationary_window hρ
  obtain ⟨s,hs,he⟩ := Mixing.time_of_width (show 1 ≤ (i.natAbs:ℝ)+1 by simp)
  have hi : i ∈ window 0 i.natAbs := by simp [mem_window]
  exact ((h s hs i.natAbs (by linarith)).finite.mono_exponent (by norm_num)).mono
    (measurable_walk _).aestronglyMeasurable (ae_of_all _ fun x => by
      simp only [Real.norm_eq_abs]
      exact (le_windowSup _ hi x).trans (le_abs_self _))

theorem lower_second (hρ : StationarySlopes ρ) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ≥0, 1 ≤ t → ∀ m : ℕ, 0 < m →
      spatialWidth t ≤ 2*m → (m:ℝ) ≤ 2*spatialWidth t →
        beta t ^ 2 ≤ K * varianceAt ρ m := by
  obtain ⟨c,hc,h⟩ := lower hρ beta_upper_growth
  refine ⟨(c^2)⁻¹,by positivity,fun t ht m hm h₁ h₂ => ?_⟩
  have h₃ := (ProbabilityTheory.variance_nonneg _ _).trans_eq
    (ProbabilityTheory.variance_eq_sub (walk_two hρ m).abs)
  simp only [Pi.pow_apply,Pi.abs_apply,sq_abs] at h₃
  have he : (∫ w, |walk m w| ∂stationaryLaw ρ) = Profiles.c ρ m := by
    unfold stationaryLaw
    rw [integral_map measurable_realSlopes.aemeasurable
      (show Measurable (fun w => |walk m w|) from continuous_abs.measurable.comp (measurable_walk _)).aestronglyMeasurable]
    simp only [walk_realSlopes]
    rfl
  rw [he] at h₃
  rw [le_inv_mul_iff₀ (by positivity), ← mul_pow]
  exact (pow_le_pow_left₀ (mul_pos hc (beta_pos t)).le (h t ht m hm h₁ h₂) 2).trans
    (sub_nonneg.mp h₃)

theorem nearby_width {m : ℕ} (hm : 1 ≤ m) :
    ∃ n : ℕ, m ≤ n ∧ (m:ℝ) ≤ spatialWidth n ∧ spatialWidth n ≤ 2*m := by
  obtain ⟨t,ht,he⟩ := Mixing.time_of_width (show 1 ≤ (m:ℝ) by exact_mod_cast hm)
  let n := ⌈(t:ℝ)⌉₊
  have ht₀ := zero_lt_one.trans_le ht
  have h₁ : (t:ℝ) ≤ n := Nat.le_ceil _
  have h₂ : t ≤ (n:ℝ≥0) := by exact_mod_cast h₁
  have h₃ : (m:ℝ) ≤ spatialWidth n := he.symm.trans_le (spatialWidth_mono ht₀ h₂)
  refine ⟨n,by exact_mod_cast h₃.trans (spatialWidth_le _),h₃,?_⟩
  have hr := (spatialWidth_ratio ht₀ h₂).1
  rw [div_le_div_iff₀ (NNReal.coe_pos.mpr (ht₀.trans_le h₂)) (spatialWidth_pos (ht₀.trans_le h₂)),
    he,NNReal.coe_natCast] at hr
  have hn : (n:ℝ) ≤ 2*t := by
    have ht' : 1 ≤ (t:ℝ) := by exact_mod_cast ht
    linarith [Nat.ceil_lt_add_one t.coe_nonneg]
  apply le_of_mul_le_mul_left _ (NNReal.coe_pos.mpr ht₀)
  linarith only [hr,mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α := ℝ) m)]

end
end KPZ.Brownian
