module

public import KPZ.Lower.Support

@[expose] public section

namespace KPZ.Lower

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Y Z : Ω → ℝ} {K p ξ δ L M T : ℝ}

def above (K ξ T : ℝ) (Y : Ω → ℝ) := {ω | (K+ξ)*T ≤ Y ω}

def below (K δ T : ℝ) (Y : Ω → ℝ) := {ω | Y ω < (K-δ)*T}

omit [MeasurableSpace Ω] in
theorem indicator_bound (h : ∀ ω, -Z ω ≤ Y ω) (ht : 0 < T) (hx : 0 < ξ)
    (hd : 0 < δ) (hl : 0 < L) (K : ℝ) (ω : Ω) :
    (above K ξ T Y).indicator (fun _ => ξ*T) ω + (K-δ)*T ≤
      Y ω + (below K δ T Y).indicator (fun _ => (|K|+L)*T) ω + Z ω^2/(L*T) := by
  have hz : 0 ≤ Z ω^2/(L*T) := by positivity
  by_cases hb : ω ∈ below K δ T Y
  · have ha : ω ∉ above K ξ T Y := by
      exact fun ha => (show Y ω < (K-δ)*T from hb).not_ge
        ((mul_le_mul_of_nonneg_right (by linarith : K-δ ≤ K+ξ) ht.le).trans ha)
    rw [Set.indicator_of_notMem ha,Set.indicator_of_mem hb]
    have he : Z ω ≤ L*T + Z ω^2/(L*T) := by
      rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
      linarith only [sq_nonneg (Z ω-L*T),sq_nonneg (Z ω),sq_nonneg (L*T)]
    linarith only [he,h ω,mul_le_mul_of_nonneg_right (le_abs_self K) ht.le,mul_pos hd ht]
  rw [Set.indicator_of_notMem hb,add_zero]
  by_cases ha : ω ∈ above K ξ T Y
  · rw [Set.indicator_of_mem ha]
    linarith only [hz,show (K+ξ)*T ≤ Y ω from ha,mul_pos hd ht]
  rw [Set.indicator_of_notMem ha,zero_add]
  exact (le_of_not_gt hb).trans (le_add_of_nonneg_right hz)

theorem integral_bound (hm : Measurable Y) (hy : Integrable Y μ)
    (hz : Integrable (fun ω => Z ω^2) μ) (h : ∀ ω, -Z ω ≤ Y ω)
    (ht : 0 < T) (hx : 0 < ξ) (hd : 0 < δ) (hl : 0 < L) (K : ℝ) :
    μ.real (above K ξ T Y)*(ξ*T)+(K-δ)*T ≤
      (∫ ω, Y ω ∂μ) + μ.real (below K δ T Y)*((|K|+L)*T) +
        (∫ ω, Z ω^2 ∂μ)/(L*T) := by
  have ha : MeasurableSet (above K ξ T Y) := measurableSet_le measurable_const hm
  have hb : MeasurableSet (below K δ T Y) := measurableSet_lt hm measurable_const
  have h₁ := (integrable_const (μ := μ) (ξ*T)).indicator ha
  have h₂ := (integrable_const (μ := μ) ((|K|+L)*T)).indicator hb
  have hu := integral_mono (h₁.add (integrable_const ((K-δ)*T)))
    ((hy.add h₂).add (hz.div_const (L*T))) (indicator_bound h ht hx hd hl K)
  rw [integral_add' (hy.add h₂) (hz.div_const (L*T)),integral_add' hy h₂] at hu
  simpa only [Pi.add_apply,integral_add h₁ (integrable_const _),integral_indicator_const _ ha,
    integral_indicator_const _ hb,integral_const,probReal_univ,smul_eq_mul,one_mul,integral_div]
    using hu

theorem tail_choice (K : ℝ) (hp : 0 < p) (hx : 0 < ξ) (hM : 0 ≤ M) :
    ∃ L > (0:ℝ), ∃ q > (0:ℝ), M/L ≤ p*ξ/4 ∧ q*(|K|+L) ≤ p*ξ/4 := by
  let L := (M+1)/(p*ξ/4)
  have hl : 0 < L := by unfold L; positivity
  refine ⟨L,hl,(p*ξ/4)/(|K|+L),by positivity,?_,(div_mul_cancel₀ _ (by positivity)).le⟩
  rw [div_le_iff₀' hl]
  unfold L
  rw [div_mul_cancel₀ _ (by positivity)]
  linarith

theorem upper_tail {q : ℝ} (hm : Measurable Y) (hy : Integrable Y μ)
    (hz : Integrable (fun ω => Z ω^2) μ) (h : ∀ ω, -Z ω ≤ Y ω)
    (ht : 0 < T) (hp : 0 < p) (hx : 0 < ξ) (hl : 0 < L)
    (hL : M/L ≤ p*ξ/4) (hq : q*(|K|+L) ≤ p*ξ/4)
    (hi : (∫ ω, Y ω ∂μ) ≤ (K+p*ξ/4)*T)
    (hj : (∫ ω, Z ω^2 ∂μ) ≤ M*T^2)
    (hb : μ.real (below K (p*ξ/4) T Y) ≤ q) :
    μ.real (above K ξ T Y) ≤ p := by
  have hu := integral_bound hm hy hz h ht hx (show 0 < p*ξ/4 by positivity) hl K
  have h₁ : (∫ ω, Z ω^2 ∂μ)/(L*T) ≤ p*ξ/4*T := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hl] at hL
    linarith only [hj,mul_le_mul_of_nonneg_right hL (sq_nonneg T)]
  have h₂ := (mul_le_mul_of_nonneg_right hb (show 0 ≤ |K|+L by positivity)).trans hq
  apply (mul_le_mul_iff_left₀ (mul_pos hx ht)).mp
  linarith only [hu,h₁,mul_le_mul_of_nonneg_right h₂ ht.le,hi]

end
end KPZ.Lower
