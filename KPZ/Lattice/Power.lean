module

public import KPZ.Lattice.Simultaneous
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

namespace KPZ.Lattice

open MeasureTheory ProbabilityTheory Penalty Real Set
noncomputable section

variable {M A : ℝ} {k : ℕ}

theorem power_integral (hk : 0 < k) (hA : 0 < A) :
    IntegrableOn (fun u : ℝ => 1/(max A u)^(k+1)) (Ioi 0) ∧
      (∫ u in Ioi (0:ℝ), 1/(max A u)^(k+1)) ≤ 2/A^k := by
  let g (u : ℝ) := 1/(max A u)^(k+1)
  have hx : EqOn g (fun _ => 1/A^(k+1)) (Ioc 0 A) :=
    fun _ hu => by simp only [g,max_eq_left hu.2]
  let r : ℝ := -((k+1:ℕ):ℝ)
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hr : r < -1 := by unfold r; push_cast; linarith
  have hy : EqOn g (fun u => u^r) (Ioi A) := by
    intro u hu
    have ht := hA.trans hu
    simp only [g,max_eq_right (le_of_lt hu),r,rpow_neg ht.le,rpow_natCast,one_div]
  have h₁ : IntegrableOn g (Ioc 0 A) :=
    (integrableOn_const (by rw [volume_Ioc]; exact ENNReal.ofReal_ne_top)).congr_fun
      hx.symm measurableSet_Ioc
  have h₂ := (integrableOn_Ioi_rpow_of_lt hr hA).congr_fun hy.symm measurableSet_Ioi
  have he : Ioc 0 A ∪ Ioi A = Ioi 0 := by
    rw [Ioc_union_Ioi (le_max_right _ _),min_eq_left hA.le]
  rw [← he]
  refine ⟨h₁.union h₂,?_⟩
  rw [setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi h₁ h₂,
    setIntegral_congr_fun measurableSet_Ioc hx,setIntegral_congr_fun measurableSet_Ioi hy,
    setIntegral_const,volume_real_Ioc,sub_zero,max_eq_left hA.le,smul_eq_mul,
    integral_Ioi_rpow_of_lt hr hA,show r+1 = -(k:ℝ) by unfold r; push_cast; ring,
    rpow_neg hA.le,rpow_natCast,neg_div_neg_eq,pow_succ]
  have hh := div_le_self (by positivity : 0 ≤ (A^k)⁻¹) hk'
  apply (add_le_add le_rfl hh).trans
  exact le_of_eq (by field_simp; ring)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : Point → Ω → ℝ} {R : ℕ}

theorem uniformTail_antitone (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : Point → Ω → ℝ) :
    Antitone (uniformTail μ Z) := by
  intro x y hxy
  apply ciSup_le
  intro z
  exact (measureReal_mono (s₁ := above Z y z) (s₂ := above Z x z)
    (fun _ h => lt_of_le_of_lt hxy h)).trans (le_uniformTail μ Z x z)

theorem power_tail (hM : 0 ≤ M) (hA : 0 < A) (hk : 0 < k)
    (ht : ∀ y u, 0 < u → μ.real (above Z u y) ≤ M/(max A u)^(2*(k+1))) :
    IntegrableOn (fun u => √(uniformTail μ Z u)) (Ioi 0) ∧
      (∫ u in Ioi (0:ℝ), √(uniformTail μ Z u)) ≤ 2*√M/A^k := by
  obtain ⟨hi,hu⟩ := power_integral hk hA
  have he : ∀ᵐ u ∂(volume.restrict (Ioi (0:ℝ))),
      √(uniformTail μ Z u) ≤ √M * (1/(max A u)^(k+1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have h : uniformTail μ Z u ≤ M/(max A u)^(2*(k+1)) :=
      ciSup_le fun y => ht y u hu
    apply (sqrt_le_sqrt h).trans
    rw [sqrt_div hM,mul_comm 2,pow_mul,sqrt_sq (by positivity)]
    exact le_of_eq (by ring)
  have hf := hi.integrable.const_mul √M
  have hI := hf.mono_nonneg (f := fun u => √(uniformTail μ Z u))
    (uniformTail_antitone μ Z).measurable.sqrt.aestronglyMeasurable
    (ae_of_all _ fun _ => sqrt_nonneg _) he
  refine ⟨hI,(integral_mono_ae hI hf he).trans ?_⟩
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hu (sqrt_nonneg M)).trans_eq (by ring)


theorem RangeBound.sparse_capped_tail (h : RangeBound μ Z R)
    (hZ : ∀ y, Measurable (Z y)) (hn : ∀ y ω, 0 ≤ Z y ω)
    (hM : 0 ≤ M) (hA : 0 < A) (hk : 0 < k)
    (ht : ∀ y u, 0 < u → μ.real (above Z u y) ≤ M/(max A u)^(2*(k+1))) (z L b) :
    Integrable (fun ω => bestList z L b (fun y => Z y ω)) μ ∧
      (∫ ω, bestList z L b (fun y => Z y ω) ∂μ) ≤
        48*b*(R+1)^2*(L+1)*√M/A^k := by
  obtain ⟨hi,hu⟩ := power_tail hM hA hk ht
  obtain ⟨h₁,h₂⟩ := h.sparse hZ hn hi z L b
  exact ⟨h₁,h₂.trans ((mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq (by ring))⟩

theorem RangeBound.sparse_power (h : RangeBound μ Z R)
    (hZ : ∀ y, Measurable (Z y)) (hn : ∀ y ω, 0 ≤ Z y ω) (hk : 0 < k)
    (ht : ∀ y u, 0 < u → μ.real {ω | u ≤ Z y ω} ≤ M/u^(2*(k+1))) (z L b) :
    Integrable (fun ω => bestList z L b (fun y => Z y ω)) μ ∧
      (∫ ω, bestList z L b (fun y => Z y ω) ∂μ) ≤
        48*b*(R+1)^2*(L+1)*√(max M 1) := by
  have hp (y : Point) (u : ℝ) (hu : 0 < u) :
      μ.real (above Z u y) ≤ max M 1/(max 1 u)^(2*(k+1)) := by
    rcases le_total 1 u with hv|hv
    · rw [max_eq_right hv]
      have hsub : above Z u y ⊆ {ω | u ≤ Z y ω} := by
        intro ω hω
        exact (show u < Z y ω from hω).le
      exact (measureReal_mono hsub).trans
        ((ht y u hu).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)))
    rw [max_eq_left hv,one_pow,div_one]
    exact measureReal_le_one.trans (le_max_right _ _)
  simpa only [one_pow,div_one] using
    h.sparse_capped_tail hZ hn (by positivity) zero_lt_one hk hp z L b

def high (A x : ℝ) := if A < x then x else 0

theorem high_measurable (A : ℝ) : Measurable (high A) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_id measurable_const

theorem high_nonneg (hA : 0 ≤ A) (x : ℝ) : 0 ≤ high A x := by
  unfold high
  split <;> linarith

omit [IsProbabilityMeasure μ] in
theorem RangeBound.high (h : RangeBound μ Z R) (A : ℝ) :
    RangeBound μ (fun y => Lattice.high A ∘ Z y) R :=
  fun S hs => iIndepFun.comp (h S hs) (fun _ => Lattice.high A) (fun _ => high_measurable A)

theorem high_tail (hA : 0 < A)
    (ht : ∀ y u, 0 < u → μ.real {ω | u ≤ Z y ω} ≤ M/u^(2*(k+1)))
    (y : Point) (u : ℝ) (hu : 0 < u) :
    μ.real (above (fun y => high A ∘ Z y) u y) ≤ M/(max A u)^(2*(k+1)) := by
  apply le_trans _ (ht y (max A u) (hA.trans_le (le_max_left _ _)))
  refine measureReal_mono ?_
  intro ω hω
  change u < high A (Z y ω) at hω
  unfold high at hω
  split at hω
  next he => exact max_le he.le hω.le
  exact absurd hω hu.not_gt

theorem RangeBound.sparse_high (h : RangeBound μ Z R)
    (hZ : ∀ y, Measurable (Z y)) (hM : 0 ≤ M) (hA : 0 < A) (hk : 0 < k)
    (ht : ∀ y u, 0 < u → μ.real {ω | u ≤ Z y ω} ≤ M/u^(2*(k+1))) (z L b) :
    Integrable (fun ω => bestList z L b (fun y => Lattice.high A (Z y ω))) μ ∧
      (∫ ω, bestList z L b (fun y => Lattice.high A (Z y ω)) ∂μ) ≤
        48*b*(R+1)^2*(L+1)*√M/A^k :=
  (h.high A).sparse_capped_tail (fun y => (high_measurable A).comp (hZ y))
    (fun _ _ => high_nonneg hA.le _) hM hA hk (high_tail hA ht) z L b

end
end KPZ.Lattice
