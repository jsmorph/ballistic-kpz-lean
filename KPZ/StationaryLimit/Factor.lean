module

public import KPZ.Drift.Bridge
public import KPZ.Mixing.Phase

@[expose] public section

namespace KPZ.StationaryLimit

open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Profiles
noncomputable section

open Mixing (phase phase_add)

variable {σ : LineLaw} {V : ℝ≥0} {ι : Type} {a b : ℝ}

private theorem bridge_factor (hb : Brownian.Law σ V) (hab : a < b) (F : Line → ℂ) (G : ℝ → ℂ)
    (hf : Measurable F) (hg : Measurable G) (he : ∀ f, F (Drift.bridge a b f) = F f) :
    (∫ f, F f * G (Drift.gap a b f) ∂(σ : Measure Line)) =
      (∫ f, F f ∂(σ : Measure Line)) * (∫ f, G (Drift.gap a b f) ∂(σ : Measure Line)) := by
  have hi := (Drift.bridge_independent hb hab).comp hf hg
  rw [show F ∘ Drift.bridge a b = F from funext he] at hi
  exact hi.integral_mul_eq_mul_integral hf.aestronglyMeasurable
    (hg.comp (Drift.continuous_gap _ _).measurable).aestronglyMeasurable

private theorem unchanged (d : ℝ) (l r θ : ι → ℝ) (s : Finset ι)
    (he : ∀ i ∈ s, Drift.segment a b 1 (r i) = Drift.segment a b 1 (l i)) (f : Line) :
    phase (∑ i ∈ s, θ i * (d * Drift.gap (l i) (r i) (Drift.bridge a b f))) =
      phase (∑ i ∈ s, θ i * (d * Drift.gap (l i) (r i) f)) := by
  apply congrArg phase
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Drift.gap,Drift.bridge,ContinuousMap.coe_mk,he i hi,sub_sub_sub_cancel_right]

theorem brownian_mean [Fintype ι] (hb : Brownian.Law σ V) (hab : a < b) (d : ℝ)
    (l r θ : ι → ℝ) (hl : ∀ i, l i ≤ a ∧ r i ≤ a) :
    (∫ f, phase (∑ i, θ i * (d * Drift.gap (l i) (r i) f)) *
      (↑(d * Drift.gap a b f) : ℂ) ∂(σ : Measure Line)) = 0 := by
  have he (i : ι) (_ : i ∈ Finset.univ) :
      Drift.segment a b 1 (r i) = Drift.segment a b 1 (l i) := by
    rw [Drift.segment_left hab.le (hl i).1,Drift.segment_left hab.le (hl i).2]
  rw [bridge_factor hb hab (fun f => phase (∑ i, θ i * (d * Drift.gap (l i) (r i) f)))
    (fun x => (↑(d*x):ℂ)) (by fun_prop) (by fun_prop) (unchanged d l r θ _ he),
    integral_complex_ofReal,integral_const_mul]
  unfold Drift.gap
  rw [integral_sub (hb.gaussian.hasGaussianLaw_eval _).integrable
    (hb.gaussian.hasGaussianLaw_eval _).integrable,hb.centered,hb.centered]
  simp

theorem brownian_separated (hb : Brownian.Law σ V) (d : ℝ) (l r θ : ι → ℝ)
    (hl : ∀ i, l i ≤ r i) (hp : Pairwise fun i j => r i ≤ l j ∨ r j ≤ l i) (s : Finset ι) :
    (∫ f, phase (∑ i ∈ s, θ i * (d * Drift.gap (l i) (r i) f)) ∂(σ : Measure Line)) =
      ∏ i ∈ s, ∫ f, phase (θ i * (d * Drift.gap (l i) (r i) f)) ∂(σ : Measure Line) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi,phase_add]
    rw [Finset.prod_insert hi,← ih]
    rcases (hl i).eq_or_lt with h|h
    · simp [h,Drift.gap]
    have he (j : ι) (hj : j ∈ s) :
        Drift.segment (l i) (r i) 1 (r j) = Drift.segment (l i) (r i) 1 (l j) := by
      rcases hp (show i ≠ j from ne_of_mem_of_not_mem hj hi |>.symm) with h'|h'
      · rw [Drift.segment_right h.le h',Drift.segment_right h.le (h'.trans (hl j))]
      rw [Drift.segment_left h.le h',Drift.segment_left h.le ((hl j).trans h')]
    simp_rw [mul_comm (phase (θ i * (d * Drift.gap (l i) (r i) _)))]
    rw [mul_comm]
    exact bridge_factor hb h (fun f => phase (∑ j ∈ s, θ j * (d * Drift.gap (l j) (r j) f)))
      (fun x => phase (θ i * (d*x))) (by fun_prop) (by fun_prop) (unchanged d l r θ s he)

end
end KPZ.StationaryLimit
