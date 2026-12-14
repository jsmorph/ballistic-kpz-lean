module

public import KPZ.Entropy.Cumulant
public import Mathlib.Analysis.Convex.Integral

@[expose] public section

namespace KPZ.Entropy

open MeasureTheory Real ProbabilityTheory
noncomputable section

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {A C : ℝ} {s : Finset ι} {Z : ι → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
theorem integrable_sup (hs : s.Nonempty) (hi : ∀ i ∈ s, Integrable (Z i) μ) :
    Integrable (s.sup' hs Z) μ := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hi a (by simp)
  | cons a s ha hs ih =>
    rw [Finset.sup'_cons hs]
    exact (hi _ (Finset.mem_cons_self _ _)).sup
      (ih fun i h => hi i (Finset.mem_cons_of_mem h))

def Moment (μ : Measure Ω) (Y : Ω → ℝ) (A : ℝ) : Prop :=
  Integrable (fun ω => exp (Y ω / A)) μ ∧
    (∫ ω, exp (Y ω / A) ∂μ) ≤ exp ((exp 1 - 1) * (∫ ω, Y ω ∂μ) / A)

theorem sign_bound (hs : s.Nonempty) (hA : 0 < A)
    (hi : ∀ i ∈ s, Integrable (Z i) μ) (hm : ∀ i ∈ s, Moment μ (Z i) A)
    (he : ∀ i ∈ s, (∫ ω, Z i ω ∂μ) ≤ C) :
    (∫ ω, s.sup' hs Z ω ∂μ) ≤ (exp 1 - 1) * C + A * log s.card := by
  have hl : 0 < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  have hp : 0 ≤ exp 1 - 1 := sub_nonneg.mpr (one_le_exp_iff.mpr zero_le_one)
  have hY := (integrable_sup hs hi).div_const A
  have hsum := integrable_finsetSum s (fun i hi => (hm i hi).1)
  have hle (ω) : exp (s.sup' hs Z ω / A) ≤ ∑ i ∈ s, exp (Z i ω / A) := by
    rw [Finset.sup'_apply]
    obtain ⟨i,h,e⟩ := Finset.exists_mem_eq_sup' hs (fun i => Z i ω)
    rw [e]
    exact Finset.single_le_sum (fun j _ => (exp_pos (Z j ω / A)).le) h
  have hex : Integrable (fun ω => exp (s.sup' hs Z ω / A)) μ :=
    hsum.mono_nonneg hY.aemeasurable.exp.aestronglyMeasurable (ae_of_all _ fun ω => (exp_pos _).le)
      (ae_of_all _ hle)
  have hj := convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
    (Filter.Eventually.of_forall fun _ => Set.mem_univ _) hY hex
  rw [integral_div] at hj
  have he' : exp ((∫ ω, s.sup' hs Z ω ∂μ) / A) ≤ exp ((exp 1 - 1) * C / A + log s.card) := by
    refine hj.trans ((integral_mono hex hsum hle).trans ?_)
    rw [integral_finsetSum s (fun i hi => (hm i hi).1),exp_add,exp_log hl,mul_comm]
    apply le_trans (Finset.sum_le_sum (fun i h =>
      (hm i h).2.trans (exp_le_exp.mpr
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (he i h) hp) hA.le))))
    rw [Finset.sum_const,nsmul_eq_mul]
  have hb := (div_le_iff₀ hA).mp (exp_le_exp.mp he')
  rw [add_mul,div_mul_cancel₀ _ hA.ne',mul_comm (log _)] at hb
  exact hb

theorem SelfBound.moment [Fintype ι] [DecidableEq ι]
    {ν : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)]
    {f : (ι → ℝ) → ℝ} (h : SelfBound f C) {X : Ω → ι → ℝ} (hx : Measurable X)
    (he : μ.map X = Measure.pi ν) {Y : Ω → ℝ} (hy : ∀ ω, f (X ω) = Y ω / A) :
    Moment μ Y A := by
  have hw : Weight (fun x => exp (f x)) (exp C) := by
    simpa only [one_mul] using h.weight zero_le_one
  constructor
  · simp_rw [← hy]
    exact (hw.comp hx).int μ
  have hv := h.cumulant ν zero_lt_one
  have hp : 0 < mgf f (Measure.pi ν) 1 := mgf_pos ((h.weight zero_le_one).int _)
  rw [cgf,log_le_iff_le_exp hp,mgf] at hv
  simp only [one_mul,← he] at hv
  rw [integral_map hx.aemeasurable hw.meas.aestronglyMeasurable,
    integral_map hx.aemeasurable h.meas.aestronglyMeasurable] at hv
  simp_rw [hy] at hv
  rwa [integral_div,← mul_div_assoc] at hv

end
end KPZ.Entropy
