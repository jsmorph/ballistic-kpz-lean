module

public import KPZ.Response.FlatCoupling

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open scoped ENNReal
open Equilibrium

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} {A u : ℝ}
  {ρ : ProbabilityMeasure Profile} {N : ℝ≥0} {R : ℕ}

theorem NormBound.interpolate (h₁ : NormBound μ X 1 (A/u^8)) (h₄ : NormBound μ X 4 (A*u))
    (hA : 0 < A) (hu : 0 < u) : NormBound μ X 2 (A/u^2) := by
  have h₂ : NormBound μ X (3 * ENNReal.ofReal (1/3)) (A/u^8) := by
    rwa [ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_one,
      ENNReal.ofReal_ofNat,one_div,ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  have h₃ : NormBound μ X (6 * ENNReal.ofReal (2/3)) (A*u) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_ofNat,
      ENNReal.ofReal_ofNat,show (6:ℝ≥0∞) * (2 / 3) = 4 by
        rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
        norm_num]
    exact h₄
  have hh : ENNReal.HolderTriple 3 6 2 := by
    constructor
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num
  have he := (h₂.abs_rpow (by norm_num)).mul (r := 2) (h₃.abs_rpow (by norm_num))
  have eq : (A/u^8)^(1/3:ℝ) * (A*u)^(2/3:ℝ) = A/u^2 := by
    rw [div_rpow hA.le (by positivity),mul_rpow hA.le hu.le,
      ← rpow_natCast_mul hu.le,show (↑(8:ℕ):ℝ)*(1/3) = 2/3+2 by norm_num,
      rpow_add hu, rpow_two]
    have h := rpow_add hA (1/3) (2/3)
    rw [show (1:ℝ)/3+2/3 = 1 by norm_num,rpow_one] at h
    field_simp
    exact h.symm
  rw [eq] at he
  apply he.mono_ae h₁.finite.aestronglyMeasurable
  apply ae_of_all
  intro x
  simp only [Pi.mul_apply]
  apply le_trans _ (le_abs_self _)
  rw [← rpow_add_of_nonneg (abs_nonneg _) (by norm_num) (by norm_num),
    show (1:ℝ)/3+2/3 = 1 by norm_num,rpow_one]

theorem Diffusive.window_four {P : Measure Heights} [IsProbabilityMeasure P]
    (hd : Diffusive P) (ht : ∀ i, MeasurePreserving (translate i) P P) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, 0 < R → NormBound P (windowSup walk R) 4 (C*√(R:ℝ)) := by
  obtain ⟨K,hK,h⟩ := hd.maximal ht (m := 24) le_rfl
  have hs := shellSum_pos
  refine ⟨(1+2^22*K*shellSum)^((4:ℝ≥0∞).toReal)⁻¹,by positivity,?_⟩
  intro R hR
  apply norm_of_tail (m := 22) (r := 1) (by norm_num) (by norm_num)
    (by decide) (by norm_num) (by positivity) hK (measurable_windowSup measurable_walk _)
  intro u hu
  rw [rpow_one]
  apply le_trans _ (h R hR _ (zero_lt_one.trans_le hu))
  apply measureReal_mono _ (measure_ne_top _ _)
  intro x hx
  by_contra hn
  change u * √(R:ℝ) < |windowSup walk R x| at hx
  apply not_lt.mpr _ hx
  rw [abs_of_nonneg (windowSup_nonneg _ _ _)]
  exact windowSup_le walk x fun i hi => le_of_not_gt fun he => hn ⟨i,hi,he⟩

theorem coupled_error_four (hρ : StationarySlopes ρ) {B : ℝ}
    (hs : NormBound (stationaryLaw ρ) (windowSup walk R) 4 A)
    (hf : NormBound (clocks N) (windowSup flatIncrement R) 4 B) :
    NormBound (coupling ρ N) (windowSup coupledError R) 4 (A+B) := by
  apply ((hs.comp (coupledSlopes_law hρ N)).add
    (hf.comp (coupledFlat_law ρ N)) (by norm_num)).mono_ae
      (measurable_windowSup measurable_coupledError R).aestronglyMeasurable
  apply ae_of_all
  intro x
  rw [abs_of_nonneg (windowSup_nonneg _ _ _)]
  apply le_trans _ (le_abs_self _)
  apply windowSup_le
  intro i hi
  exact (abs_sub _ _).trans (add_le_add (le_windowSup walk hi _)
    (le_windowSup flatIncrement hi _))

end Response

end
end KPZ
