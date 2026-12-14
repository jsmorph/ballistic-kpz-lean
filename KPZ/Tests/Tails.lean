module

public import KPZ.Tests.Policy

@[expose] public section

namespace KPZ.Tests

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def Tail (μ : Measure Ω) (Z : Ω → ℝ) (M : ℝ) :=
  ∀ u, 0 < u → μ.real {ω | u ≤ Z ω} ≤ M/u^2

variable [IsProbabilityMeasure μ] {X Y Z : Ω → ℝ} {M N A : ℝ} {p : ℕ}

theorem Tail.const (μ : Measure Ω) [IsProbabilityMeasure μ] (a : ℝ) :
    Tail μ (fun _ => a) (a^2) := by
  intro u hu
  by_cases h : u ≤ a
  · exact measureReal_le_one.trans ((one_le_div (by positivity)).mpr (by gcongr))
  simp only [h,Set.ofPred_false,measureReal_empty]
  positivity

theorem Tail.mono (h : Tail μ X M) (h₁ : ∀ ω, Z ω ≤ X ω) : Tail μ Z M :=
  fun u hu => (measureReal_mono (s₂ := {ω | u ≤ X ω}) (fun ω hw =>
    le_trans (show u ≤ Z ω from hw) (h₁ ω))).trans (h _ hu)

theorem Tail.add (h : Tail μ X M) (k : Tail μ Y N) :
    Tail μ (fun ω => X ω + Y ω) (4*(M+N)) := by
  intro u hu
  have he : {ω | u ≤ X ω + Y ω} ⊆ {ω | u/2 ≤ X ω} ∪ {ω | u/2 ≤ Y ω} := by
    intro ω hw
    simp only [Set.mem_union,Set.mem_ofPred_eq] at hw ⊢
    by_contra! hh
    linarith
  refine ((measureReal_mono he).trans (measureReal_union_le _ _)).trans ?_
  apply (add_le_add (h _ (show 0 < u/2 by positivity)) (k _ (by positivity))).trans
  exact le_of_eq (by field_simp; ring)

omit [IsProbabilityMeasure μ] in
theorem Tail.scale (h : Tail μ X M) (hA : 0 < A) :
    Tail μ (fun ω => A*X ω) (A^2*M) := by
  intro u hu
  simp_rw [← div_le_iff₀' hA]
  refine (h (u/A) (by positivity)).trans ?_
  rw [div_pow,div_div_eq_mul_div,mul_comm]

theorem Tail.of_power (ht : ∀ u, 0 < u → μ.real {ω | u ≤ X ω} ≤ M/u^p) (hp : 2 ≤ p) :
    Tail μ X (max M 1) := by
  intro u hu
  rcases le_total u 1 with h|h
  · apply measureReal_le_one.trans
    rw [one_le_div (by positivity)]
    exact (pow_le_one₀ hu.le h).trans (le_max_right _ _)
  apply (ht u hu).trans
  exact (div_le_div_of_nonneg_right (le_max_left M (1:ℝ)) (by positivity)).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ h hp))

theorem Tail.pow (ht : ∀ u, 0 < u → μ.real {ω | u ≤ X ω} ≤ M/u^(2*p))
    (hn : ∀ ω, 0 ≤ X ω) (hp : 0 < p) : Tail μ (fun ω => X ω^p) M := by
  intro u hu
  let r := u ^ (p:ℝ)⁻¹
  have hr : 0 < r := by unfold r; positivity
  have he : r^p = u := Real.rpow_inv_natCast_pow hu.le hp.ne'
  have hs : {ω | u ≤ X ω^p} ⊆ {ω | r ≤ X ω} := fun ω hw =>
    (pow_le_pow_iff_left₀ hr.le (hn ω) hp.ne').mp (he.le.trans hw)
  refine (measureReal_mono hs).trans ((ht r hr).trans ?_)
  rw [mul_comm 2,pow_mul,he]

theorem Tail.high (h : Tail μ X M) (hi : Integrable X μ) (hM : 0 ≤ M) (hA : 0 < A) :
    Integrable (fun ω => Lattice.high A (X ω)) μ ∧
      ∫ ω, Lattice.high A (X ω) ∂μ ≤ 2*M/A := by
  have hm := (Lattice.high_measurable A).comp_aemeasurable hi.aemeasurable
  have hI : Integrable (fun ω => Lattice.high A (X ω)) μ := by
    apply hi.mono hm.aestronglyMeasurable
    apply ae_of_all
    intro ω
    rw [Function.comp_apply,Lattice.high]
    split <;> simp
  refine ⟨hI,?_⟩
  obtain ⟨hg,hg'⟩ := Lattice.power_integral (k := 1) (by decide) hA
  rw [hI.integral_eq_integral_meas_le (ae_of_all _ fun _ => Lattice.high_nonneg hA.le _)]
  apply (integral_mono_of_nonneg (ae_of_all _ fun _ => measureReal_nonneg)
    (hg.integrable.const_mul M) ?_).trans
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hg' hM).trans_eq (by ring)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  change 0 < u at hu
  have he : {ω | u ≤ Lattice.high A (X ω)} ⊆ {ω | max A u ≤ X ω} := by
    intro ω hw
    change u ≤ Lattice.high A (X ω) at hw
    unfold Lattice.high at hw
    split at hw
    next hx => exact max_le hx.le hw
    exact (hu.not_ge hw).elim
  exact ((measureReal_mono he).trans (h _ (hA.trans_le (le_max_left _ _)))).trans_eq (by ring)

theorem Tail.mean (h : Tail μ X M) (hi : Integrable X μ) (hM : 0 ≤ M) :
    ∫ ω, X ω ∂μ ≤ 1 + 2*M := by
  obtain ⟨hh,hh'⟩ := h.high hi hM zero_lt_one
  have ha (ω : Ω) : X ω ≤ 1 + Lattice.high 1 (X ω) := by
    unfold Lattice.high
    split <;> linarith
  refine (integral_mono hi ((integrable_const 1).add hh) ha).trans ?_
  simp only [Pi.add_apply,integral_add (integrable_const 1) hh]
  simpa using add_le_add_right hh' 1

end
end KPZ.Tests
