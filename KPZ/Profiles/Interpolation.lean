module

public import KPZ.Profiles.Cover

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

abbrev Line := C(ℝ,ℝ)
abbrev LineLaw := ProbabilityMeasure Line

scoped instance : PolishSpace Line := polishSpace_continuousMap_real ℝ

def coord (n : ℕ) (i : ℤ) : Profile → ℝ := (beta n)⁻¹ • value i

@[fun_prop]
theorem continuous_coord (n : ℕ) (i : ℤ) : Continuous (coord n i) :=
  continuous_const.smul (continuous_value i)

def scaled (n : ℕ) (w : Profile) : Line where
  toFun x := line (spatialWidth n * x) (coord n) w
  continuous_toFun := continuous_line (f := fun i _ => coord n i w)
    (by fun_prop) (fun _ => continuous_const)

@[fun_prop]
theorem measurable_scaled (n : ℕ) : Measurable (scaled n) :=
  ContinuousMap.measurable_iff_eval.mpr fun _ => measurable_line _ fun _ =>
    (continuous_coord _ _).measurable

@[simp]
theorem scaled_zero (n : ℕ) (w : Profile) : scaled n w 0 = 0 := by
  change line _ (coord n) w = _
  simp [coord,line]

theorem scaled_grid (hn : 0 < n) (i : ℤ) (w : Profile) :
    scaled n w ((i:ℝ)/spatialWidth n) = value i w / beta n := by
  change line _ (coord n) w = _
  have hw := spatialWidth_pos (Nat.cast_pos.mpr hn)
  rw [mul_div_cancel₀ _ hw.ne',line_int]
  simp [coord,div_eq_mul_inv,mul_comm]

def lineLaw (ρ : ProbabilityMeasure Profile) (n : ℕ) : LineLaw :=
  ρ.map (scaled n)

theorem lineLaw_eq (ρ : ProbabilityMeasure Profile) (n : ℕ) :
    (lineLaw ρ n : Measure Line) = (ρ : Measure Profile).map (scaled n) := rfl

theorem input_bound (hρ : StationarySlopes ρ) (hD : 1 ≤ D)
    (hp : 1 ≤ p₀) (hp' : p₀ ≠ ∞) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ≥0, 1 ≤ t → ∀ i j : ℤ, |(i:ℝ)-j| ≤ D*spatialWidth t →
      NormBound (ρ : Measure Profile) (value i - value j) p₀ (C*beta t) := by
  obtain ⟨C,hC,h⟩ := window_moments hρ angular_contraction Centered.tail beta_growth
    superlinear_loss hD hp hp'
  refine ⟨C,hC,fun t ht i j hij => ?_⟩
  have hw := spatialWidth_pos (zero_lt_one.trans_le ht)
  have hi : i-j ∈ window 0 ⌊D*spatialWidth t⌋₊ :=
    (window_iff (by positivity)).mpr (by rw [Int.cast_sub]; exact hij)
  refine ((h t ht).comp (hρ.translation j)).mono_ae
    ((continuous_value _).sub (continuous_value _)).aestronglyMeasurable ?_
  apply ae_of_all
  intro w
  rw [Function.comp_apply,abs_of_nonneg (excursion_nonneg _ _),Pi.sub_apply]
  simpa [value,pin_shift] using pin_le_excursion hi (shift j w)

theorem grid_resolve (hn : 0 < n) (hne : i ≠ j) (hD : 1 ≤ D)
    (hij : |(i:ℝ)-j| ≤ D*spatialWidth n) :
    ∃ s : ℝ≥0, 1 ≤ s ∧ s ≤ n ∧ |(i:ℝ)-j| ≤ D*spatialWidth s ∧
      (s:ℝ)/n ≤ dist ((i:ℝ)/spatialWidth n) ((j:ℝ)/spatialWidth n) := by
  have hn' : 0 < (n:ℝ≥0) := Nat.cast_pos.mpr hn
  have hn'' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hw := spatialWidth_pos hn'
  let d := |(i:ℝ)-j| / spatialWidth n
  rw [Real.dist_eq,← sub_div,abs_div,abs_of_pos hw]
  have ha : 1 ≤ |(i:ℝ)-j| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)
  have hd : 0 < d := div_pos (zero_lt_one.trans_le ha) hw
  rcases le_total 1 d with h|h
  · exact ⟨n,by exact_mod_cast hn,le_rfl,hij,by simpa [hn''.ne'] using h⟩
  let s : ℝ≥0 := ⟨d*n,by positivity⟩
  have hs : (s:ℝ) = d*n := rfl
  have hh : |(i:ℝ)-j| ≤ spatialWidth s := by
    rw [← div_mul_cancel₀ |(i:ℝ)-j| hw.ne']
    exact Intrinsic.width_lower_ratio (NNReal.coe_pos.mp (by rw [hs]; positivity)) hn'
      h (by rw [NNReal.coe_natCast,hs])
  refine ⟨s,?_,?_,hh.trans (le_mul_of_one_le_left ((abs_nonneg _).trans hh) hD),?_⟩
  · exact NNReal.coe_le_coe.mp (by rw [NNReal.coe_one]; exact ha.trans (hh.trans (spatialWidth_le s)))
  · rw [← NNReal.coe_le_coe,NNReal.coe_natCast,hs]
    exact mul_le_of_le_one_left hn''.le h
  · rw [hs,mul_div_cancel_right₀ _ hn''.ne']

theorem grid_increment (hρ : StationarySlopes ρ) (hD : 1 ≤ D)
    (hp : 1 ≤ p₀) (hp' : p₀ ≠ ∞) (hα : 0 < α) (hR : 0 < R)
    (hg : ∀ s t : ℝ≥0, 1 ≤ s → s ≤ t → beta s ≤ R*((s:ℝ)/t)^α*beta t) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ i j : ℤ, |(i:ℝ)-j| ≤ D*spatialWidth n →
      eLpNorm (coord n i - coord n j) p₀ (ρ : Measure Profile) ≤
        ENNReal.ofReal (C*dist ((i:ℝ)/spatialWidth n) ((j:ℝ)/spatialWidth n)^α) := by
  obtain ⟨C,hC,h⟩ := input_bound hρ hD hp hp'
  refine ⟨C*R,by positivity,fun n hn i j hij => ?_⟩
  by_cases he : i = j
  · simp [he]
  obtain ⟨s,hs,hs',hi,hd⟩ := grid_resolve hn he hD hij
  have hβ := beta_pos n
  have hu := (h s hs i j hi).const_mul (inv_nonneg.mpr hβ.le)
  rw [coord,coord,← smul_sub]
  apply (ENNReal.le_ofReal_iff_toReal_le hu.finite.eLpNorm_ne_top (by positivity)).mpr
  rw [toReal_eLpNorm]
  apply hu.bound.trans
  rw [inv_mul_le_iff₀ hβ,mul_assoc C]
  have hh := hg s n hs hs'
  rw [NNReal.coe_natCast] at hh
  have hf := hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) hd hα.le) hR.le) hβ.le)
  linarith only [mul_le_mul_of_nonneg_left hf hC.le]

end
end KPZ.Profiles
