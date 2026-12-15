module

public import KPZ.StationaryLimit.Moments

@[expose] public section

namespace KPZ.StationaryLimit

open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Equilibrium Calibration Fields Profiles Interpolation
open Response (VarianceRate stationaryLaw NormBound)
noncomputable section

variable {ρ : ProbabilityMeasure Profile} {σ : LineLaw} {V D : ℝ≥0} {m : ℕ}

variable {ι : Type} [Fintype ι]

theorem value_mem (hρ : StationarySlopes ρ) (i : ℤ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (he : p ≠ ∞) :
    MemLp (value i) p (ρ : Measure Profile) := by
  obtain ⟨s,hs,hw⟩ := Mixing.time_of_width (show 1 ≤ |(i:ℝ)|+1 by linarith [abs_nonneg (i:ℝ)])
  obtain ⟨_,_,h⟩ := input_bound hρ le_rfl hp he
  have hx := (h s hs i 0 (by rw [Int.cast_zero,sub_zero,one_mul,hw]; linarith)).finite
  simpa only [show value 0 = 0 from funext value_zero,sub_zero] using hx

private theorem integrable_product (X : ι → Profile → ℝ)
    (h : ∀ i, ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ → MemLp (X i) p (ρ : Measure Profile))
    (k : ι → ℕ) :
    Integrable (fun w => ∏ i, X i w ^ k i) (ρ : Measure Profile) := by
  have hm (i : ι) : BoundedMoments ρ (fun _ => X i) := by
    intro p hp he
    exact ⟨_,Eventually.of_forall fun _ => ⟨h i p hp he,le_rfl⟩⟩
  obtain ⟨_,hh⟩ := BoundedMoments.prod (fun i => (hm i).pow (k i)) Finset.univ 1
    le_rfl (by norm_num)
  obtain ⟨_,hb⟩ := hh.exists
  exact hb.finite.integrable le_rfl

theorem finite (hρ : StationarySlopes ρ) (m : ℕ) (x : ι → ℝ) (p : ι → ℕ) :
    Integrable (fun w => ∏ i, rescaled m w (x i) ^ p i) (ρ : Measure Profile) := by
  refine integrable_product (fun i w => rescaled m w (x i)) ?_ p
  intro i q hq he
  simp only [rescaled,ContinuousMap.coe_mk,line,smul_eq_mul,div_eq_mul_inv]
  exact (((value_mem hρ _ hq he).const_mul _).add
    ((value_mem hρ _ hq he).const_mul _)).mul_const _

theorem finite_floor (hρ : StationarySlopes ρ) (m : ℕ) (x : ι → ℝ) (p : ι → ℕ) :
    Integrable (fun w => ∏ i, (value ⌊m*x i⌋ w / √m) ^ p i) (ρ : Measure Profile) :=
  integrable_product (fun i w => value ⌊m*x i⌋ w / √m)
    (fun i _ hq he => by simp only [div_eq_mul_inv]; exact (value_mem hρ _ hq he).mul_const _) p

theorem finite_limit (hρ : StationarySlopes ρ) (hV : 0 < V)
    (hv : VarianceRate (stationaryLaw ρ) V) (hb : Brownian.Law σ 1) (x : ι → ℝ) (p : ι → ℕ) :
    Integrable (fun f : Line => ∏ i, (√(V:ℝ)*f (x i)) ^ p i) (σ : Measure Line) := by
  have hm := BoundedMoments.prod (fun i =>
    (moving_bound hρ hV hv (tendsto_const_nhds (x := x i))).pow (p i)) Finset.univ
  obtain ⟨C,hC⟩ := hm 2 (by norm_num) (by norm_num)
  have ht := (distribution hρ hV hv hb).continuous_comp
    (show Continuous (fun f : Line => ∏ i, f (x i) ^ p i) by fun_prop)
  have hi := (weak_second_moment ht (hC.mono fun _ h => h.square_integral)).1
  have he := ((memLp_two_iff_integrable_sq
    ht.aemeasurable_limit.aestronglyMeasurable).mpr hi).integrable (by norm_num)
  simpa only [Function.comp_def,dilation_apply,one_mul] using he

end
end KPZ.StationaryLimit
