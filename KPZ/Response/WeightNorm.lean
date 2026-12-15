module

public import KPZ.Response.ErrorMass

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Marks Fields Calibration

namespace Truncation

open scoped ENNReal

private theorem flat_norm {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℝ≥0, 1 ≤ (n:ℝ) → ∀ t : ℝ≥0, (t:ℝ) ≤ (n:ℝ)^2 →
      ∀ i : ℤ, NormBound (clocks t) (flatLevel i) p (B*(n:ℝ)^2) := by
  have hB : 0 < branching 1 := by unfold branching; positivity
  obtain ⟨m,hm⟩ := exists_nat_gt p.toReal
  have hm' : 0 < m := Nat.cast_pos.mp (ENNReal.toReal_nonneg.trans_lt hm)
  have hf : 0 < (Nat.factorial (m+2):ℝ) := by positivity
  have hs := shellSum_pos
  let D := ((1+2^m*(Nat.factorial (m+2):ℝ)*shellSum)^p.toReal⁻¹)
  refine ⟨D*(branching 1+1),by unfold D; positivity,?_⟩
  intro n hn t ht i
  have hn₀ := zero_lt_one.trans_le hn
  rw [mul_assoc]
  apply norm_of_tail (m := m) (r := 1) hp hp'
    hm' (by simpa using hm.le) (by positivity) hf (measurable_flatLevel i)
  intro u hu
  have hu₀ := zero_lt_one.trans_le hu
  apply le_trans _ ((short_seed_tail t i u).trans ?_)
  · apply measureReal_mono _ (measure_ne_top _ _)
    intro ω hω
    change u^(1:ℝ)*((branching 1+1)*(n:ℝ)^2) < |(seed i ω:ℝ)| at hω
    rw [rpow_one,abs_of_nonneg (by positivity)] at hω
    change branching 1*t+u < (seed i ω:ℝ)
    linarith only [hω,mul_le_mul_of_nonneg_left ht hB.le,
      le_mul_of_one_le_left (mul_pos hB (by positivity : 0 < (n:ℝ)^2)).le hu,
      le_mul_of_one_le_right hu₀.le (one_le_pow₀ hn (n := 2))]
  · rw [exp_neg,← one_div,div_le_div_iff₀ (exp_pos _) (by positivity),one_mul,mul_comm]
    exact (div_le_iff₀ hf).mp (pow_div_factorial_le_exp u hu₀.le (m+2))

theorem P_measurable (z : ℤ) : Measurable (Experiment.P z) := by
  let F := fun i : ℤ => fun p : Slices => |flatLevel i p.2 - flatLevel z p.2|
  have hm (i) : Measurable (F i) :=
    continuous_abs.measurable.comp (((measurable_flatLevel _).comp measurable_snd).sub
      ((measurable_flatLevel _).comp measurable_snd))
  have hs := Finset.measurable_sup' (show (window z 2).Nonempty from ⟨z,by simp⟩)
    (f := F) (fun i _ => hm i)
  convert (measurable_const (a := (2:ℝ))).add hs using 1
  funext p
  simp only [Experiment.P,Pi.add_apply,Finset.sup'_apply,F]

private theorem two_norm {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ℝ≥0∞} (hp : p ≠ 0) : NormBound μ (fun _ => (2:ℝ)) p 2 := by
  refine ⟨memLp_const _,?_⟩
  rw [lpNorm_const hp (NeZero.ne _),Real.norm_of_nonneg zero_le_two,
    probReal_univ,Real.one_rpow,mul_one]

theorem P_norm_of_power {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℝ≥0, 1 ≤ (n:ℝ) → ∀ s t : ℝ≥0, (t:ℝ) ≤ (n:ℝ)^2 →
      ∀ z : ℤ, NormBound ((clocks s).prod (clocks t)) (Experiment.P z) p (B*(n:ℝ)^2) := by
  obtain ⟨B,hB,h⟩ := flat_norm hp hp'
  refine ⟨2+10*B,by positivity,?_⟩
  intro n hn s t ht z
  let μ := (clocks s).prod (clocks t)
  have hf (i) : NormBound μ (flatLevel i ∘ Prod.snd) p (B*(n:ℝ)^2) :=
    (h n hn t ht i).comp measurePreserving_snd
  have hh := NormBound.finset_sum hp
    (fun i => ((hf i).sub (hf z) hp).abs) (window z 2)
  refine ((two_norm ((zero_lt_one.trans_le hp).ne')).add hh hp).mono_ae
    (P_measurable z).aestronglyMeasurable ?_ |>.mono ?_
  · refine ae_of_all _ fun p => ?_
    rw [abs_of_nonneg (Experiment.P_pos z p).le]
    apply le_trans _ (le_abs_self _)
    exact add_le_add le_rfl ((Finset.sup'_le_iff _ _).mpr fun i hi =>
      Finset.single_le_sum (f := fun j => |flatLevel j p.2 - flatLevel z p.2|)
        (fun _ _ => abs_nonneg _) hi)
  · rw [window_card]
    push_cast
    linarith only [one_le_pow₀ hn (n := 2)]

theorem P_norm :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℝ≥0, 1 ≤ (n:ℝ) → ∀ s t : ℝ≥0, (t:ℝ) ≤ (n:ℝ)^2 →
      ∀ z : ℤ, NormBound ((clocks s).prod (clocks t)) (Experiment.P z) 4 (B*(n:ℝ)^2) :=
  P_norm_of_power (by norm_num) (by norm_num)

def weightBound (z : ℤ) (p : Slices) := 16 * (Experiment.P z p)^2 + 2

theorem weight_four :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℝ≥0, 1 ≤ (n:ℝ) → ∀ s t : ℝ≥0, (t:ℝ) ≤ (n:ℝ)^2 →
      ∀ z : ℤ, NormBound ((clocks s).prod (clocks t)) (weightBound z) 4 (B*(n:ℝ)^4) := by
  obtain ⟨B,hB,h⟩ := P_norm_of_power (by norm_num : (1:ℝ≥0∞) ≤ 8) (by norm_num)
  have : ENNReal.HolderTriple 8 8 4 := by
    constructor
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num
  refine ⟨16*B^2+2,by positivity,fun n hn s t ht z => ?_⟩
  have h₁ := h n hn s t ht z
  have h₂ : NormBound ((clocks s).prod (clocks t)) (Experiment.P z ^ 2) 4 ((B*(n:ℝ)^2)^2) := by
    rw [pow_two,pow_two]
    exact h₁.mul h₁
  have hh := (h₂.const_mul (by norm_num : (0:ℝ) ≤ 16)).add
    (two_norm (by norm_num)) (by norm_num)
  exact hh.mono (by linarith only [one_le_pow₀ hn (n := 4)])

theorem weight_norm :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℝ≥0, 1 ≤ (n:ℝ) → ∀ s t : ℝ≥0, (t:ℝ) ≤ (n:ℝ)^2 →
      ∀ z : ℤ, NormBound ((clocks s).prod (clocks t)) (weightBound z) 2 (B*(n:ℝ)^4) := by
  obtain ⟨B,hB,h⟩ := weight_four
  exact ⟨B,hB,fun n hn s t ht z => (h n hn s t ht z).down (by norm_num)⟩

theorem indicator_norm {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E : Set Ω} {d : ℝ} (he : MeasurableSet E) (hd : 0 ≤ d) (hb : μ.real E ≤ d^2) :
    NormBound μ (E.indicator fun _ => (1:ℝ)) 2 d := by
  refine ⟨(memLp_const _).indicator he.nullMeasurableSet,?_⟩
  rw [← toReal_eLpNorm,eLpNorm_indicator_const he.nullMeasurableSet
    (by norm_num) (by norm_num),eNorm_one,one_mul,← ENNReal.toReal_rpow]
  norm_num
  apply (rpow_le_rpow measureReal_nonneg hb (by positivity)).trans_eq
  rw [← rpow_natCast_mul hd]
  norm_num

theorem restricted_lintegral {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E : Set Ω} {B d : ℝ} {F W : Ω → ℝ}
    (he : MeasurableSet E) (hd : 0 ≤ d) (hb : μ.real E ≤ d^2)
    (hW : NormBound μ W 2 B) (hw : ∀ ω, 0 ≤ W ω)
    (hs : ∀ᵐ ω ∂μ, F ω ≤ W ω ∧ (ω ∉ E → F ω = 0)) :
    ∫⁻ ω, ENNReal.ofReal (F ω) ∂μ ≤ ENNReal.ofReal (B*d) := by
  let I := E.indicator fun _ => (1:ℝ)
  have hI : NormBound μ I 2 d := indicator_norm he hd hb
  have h : NormBound μ (W * I) 1 (B*d) := hW.mul hI
  have hn : 0 ≤ᵐ[μ] (W*I) := ae_of_all _ fun ω =>
    mul_nonneg (hw ω) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (h.mean le_rfl)))
  rw [ofReal_integral_eq_lintegral_ofReal (memLp_one_iff_integrable.mp h.finite) hn]
  refine lintegral_mono_ae (hs.mono fun ω hω => ENNReal.ofReal_mono ?_)
  by_cases hω' : ω ∈ E
  · simpa [I,hω'] using hω.1
  · simp [I,hω',hω.2 hω']

end Truncation

end Response

end
end KPZ
