module

public import KPZ.Fields.Tiling

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Equilibrium Intervals

variable {π : ProbabilityMeasure Profile} {a b : ℝ} {t : ℝ≥0} {R : ℝ}

theorem vertical_coarse (hπ : StationarySlopes π) (t : ℝ≥0) :
    (∫ p, |Z t p| ∂(π : Measure Profile).prod (clocks t)) ≤ 2*(speed*t) := by
  obtain ⟨hi,hz⟩ := Z_centered hπ t
  calc
    _ ≤ ∫ p, Z t p + 2*(speed*t) ∂(π : Measure Profile).prod (clocks t) := by
      apply integral_mono_ae hi.abs (hi.add (integrable_const _))
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae (regular_ae t)] with p hp
      change |Z t p| ≤ Z t p + 2*(speed*t)
      rw [abs_le,Z]
      constructor <;> linarith [rise_nonneg hp 0 p.1,mul_nonneg speed_pos.le t.coe_nonneg]
    _ = _ := by rw [integral_add hi (integrable_const _),hz,integral_const,probReal_univ,one_smul,
      zero_add]

theorem mean_vertical (hk : LocalKernel 0.99) :
    ∃ C : ℝ, 0 < C ∧ ∀ {π : ProbabilityMeasure Profile}, StationarySlopes π →
      ∀ t : ℝ≥0, 1 ≤ t →
        (∫ p, |Z t p| ∂(π : Measure Profile).prod (clocks t)) ≤ C * beta t := by
  obtain ⟨D,hD,h⟩ := cell_cost hk
  obtain ⟨T,hT⟩ := eventually_atTop.1 h
  have hv := speed_pos
  let C := 2*(speed*T+D)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro π hπ t ht
  rcases le_total t T with ht'|ht'
  · exact (vertical_coarse hπ t).trans (le_trans (by
      unfold C; linarith [mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht') hv.le] :
        2*(speed*t) ≤ C) (le_mul_of_one_le_right hC.le (beta_one_le t)))
  · obtain ⟨Y,B,hy⟩ := hT t ht'
    apply (hy.vertical_mean hπ (zero_lt_one.trans_le ht)).trans
    unfold C
    linarith [mul_nonneg (mul_nonneg hv.le T.coe_nonneg) (beta_pos t).le]

theorem vertical_law (hπ : StationarySlopes π) (hab : b-a = (t : ℝ)) :
    (∫ z, |H b 0 z - H a 0 z| ∂joint hπ) =
      ∫ p, |Z t p| ∂(π : Measure Profile).prod (clocks t) := by
  have he : a ≤ b := sub_nonneg.mp (hab.ge.trans' t.coe_nonneg)
  have hd : duration a b = t := by simp [duration,hab]
  have hp := state_clocks hπ he
  rw [hd] at hp
  have hm : Measurable (fun p => |Z t p|) :=
    continuous_abs.measurable.comp ((measurable_rise 0).sub measurable_const)
  rw [← integral_preserving hp hm]
  apply integral_congr_ae
  filter_upwards [H_vertical hπ he] with z hz
  rw [hz,hab]
  rfl

def maxIncrement (a : ℝ) (t : ℝ≥0) (R : ℝ) (z : Trajectory) : ℝ :=
  excursion (window 0 ⌊R*spatialWidth t⌋₊) (state a z)

theorem maxIncrement_integrable (hπ : StationarySlopes π) (a : ℝ) (t : ℝ≥0) (R : ℝ) :
    Integrable (maxIncrement a t R) (joint hπ) :=
  (state_law hπ a).integrable_comp_of_integrable (excursion_integrable hπ _)

theorem maxIncrement_mean (hπ : StationarySlopes π) (a : ℝ) (t : ℝ≥0) (R : ℝ) :
    (∫ z, maxIncrement a t R z ∂joint hπ) = meanExcursion π ⌊R*spatialWidth t⌋₊ :=
  integral_preserving (state_law hπ a) (excursion_continuous _).measurable

theorem maxIncrement_spec (a : ℝ) (ht : 0 < t) (hR : 0 ≤ R) (z : Trajectory) :
    IsGreatest {v | ∃ j : ℤ, |(j : ℝ)| ≤ R*spatialWidth t ∧ v = |H a j z - H a 0 z|}
      (maxIncrement a t R z) := by
  let W := window 0 ⌊R*spatialWidth t⌋₊
  let y := state a z
  have h0 : 0 ∈ W := by simp [W]
  have he (i : ℤ) : i ∈ W ↔ |(i : ℝ)| ≤ R*spatialWidth t := by
    rw [show W = window 0 ⌊R*spatialWidth t⌋₊ from rfl,mem_window,sub_zero,
      Nat.le_floor_iff (mul_nonneg hR (spatialWidth_pos ht).le),cast_abs_int]
  have hmax (i : ℤ) (hi : i ∈ W) : |H a i z - H a 0 z| ≤ maxIncrement a t R z := by
    rw [H_from_origin]
    exact pin_le_excursion hi y
  constructor
  · have hchoose (s : ℝ) (hs : s = 1 ∨ s = -1) : ∃ i ∈ W, peak W s y ≤ |H a i z - H a 0 z| := by
      obtain ⟨i,hi,h⟩ := Finset.exists_mem_eq_sup' (Finset.insert_nonempty (0 : ℤ) W)
        (fun i => s * (pin y i : ℝ))
      rw [Finset.insert_eq_of_mem h0] at hi
      refine ⟨i,hi,?_⟩
      rw [peak,Finset.sup'_apply,h,H_from_origin]
      rcases hs with rfl|rfl
      · rw [one_mul]; exact le_abs_self _
      · rw [neg_one_mul]; exact neg_le_abs _
    rcases max_choice (peak W 1 y) (peak W (-1) y) with h|h
    · obtain ⟨i,hi,hl⟩ := hchoose 1 (Or.inl rfl)
      exact ⟨i,(he i).mp hi,le_antisymm (h.le.trans hl) (hmax i hi)⟩
    · obtain ⟨i,hi,hl⟩ := hchoose (-1) (Or.inr rfl)
      exact ⟨i,(he i).mp hi,le_antisymm (h.le.trans hl) (hmax i hi)⟩
  · rintro v ⟨i,hi,rfl⟩
    exact hmax i ((he i).mpr hi)

/-- Section 20, first absolute moments, with linear dependence on the window radius. -/
theorem first_moment (hπ : StationarySlopes π) (hk : LocalKernel 0.99) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ≥0, 1 ≤ t → ∀ R : ℝ, 0 ≤ R →
      (∫ z, maxIncrement 0 t R z ∂joint hπ) + (∫ z, |H 0 0 z - H (-t) 0 z| ∂joint hπ) ≤
        C*(R+1)*beta t := by
  obtain ⟨A,hA,h1⟩ := mean_window hπ hk
  obtain ⟨B,hB,h2⟩ := mean_vertical hk
  refine ⟨A+B,by positivity,?_⟩
  intro t ht R hR
  rw [maxIncrement_mean,vertical_law hπ (by ring : (0 : ℝ) - -(t : ℝ) = (t : ℝ))]
  linarith [h1 t ht R hR,h2 hπ t ht,mul_nonneg (mul_nonneg hB.le hR) (beta_pos t).le]

end
end KPZ.Fields
