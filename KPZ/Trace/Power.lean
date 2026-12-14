module

public import KPZ.Trace.Level

@[expose] public section

namespace KPZ.Trace

open MeasureTheory Real Set Penalty KPZ.Lattice Filter Topology
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : Point → Ω → ℝ} {A r R : ℕ} {H δ M : ℝ}

theorem power_integral {a : ℝ} (ha : 0 < a) (hd : 0 < δ) :
    IntegrableOn (fun u : ℝ => (max a u)^(-(1+δ))) (Ioi 0) ∧
    (∫ u in Ioi (0:ℝ), (max a u)^(-(1+δ))) = (1+1/δ)*a^(-δ) := by
  let d := -(1+δ)
  have h₁ : d < -1 := by unfold d; linarith
  let f (u : ℝ) := (max a u)^d
  have hlo : EqOn f (fun _ => a^d) (Ioc 0 a) :=
    fun _ hu => by simp only [f,max_eq_left hu.2]
  have hhi : EqOn f (fun u => u^d) (Ioi a) :=
    fun _ hu => by simp only [f,max_eq_right (le_of_lt hu)]
  have hl : IntegrableOn f (Ioc 0 a) :=
    (integrableOn_const (by rw [volume_Ioc]; exact ENNReal.ofReal_ne_top)).congr_fun
      hlo.symm measurableSet_Ioc
  have hr := (integrableOn_Ioi_rpow_of_lt h₁ ha).congr_fun hhi.symm measurableSet_Ioi
  have he : Ioc 0 a ∪ Ioi a = Ioi 0 := by
    rw [Ioc_union_Ioi (le_max_right _ _),min_eq_left ha.le]
  change IntegrableOn f _ ∧ (∫ u in Ioi (0:ℝ), f u) = _
  rw [← he]
  refine ⟨hl.union hr,?_⟩
  have e : d + 1 = -δ := by unfold d; ring
  rw [setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hl hr,
    setIntegral_congr_fun measurableSet_Ioc hlo,setIntegral_congr_fun measurableSet_Ioi hhi,
    setIntegral_const,volume_real_Ioc,sub_zero,max_eq_left ha.le,smul_eq_mul,
    integral_Ioi_rpow_of_lt h₁ ha, e, mul_comm a,← rpow_add_one ha.ne',e]
  ring

def mass (δ : ℝ) (A : ℕ) := (2:ℝ)^(1+δ)*(1+1/δ)*(A:ℝ)^(-δ)

theorem mass_limit (hd : 0 < δ) : Tendsto (mass δ) atTop (𝓝 0) := by
  unfold mass
  simpa only [Function.comp_apply,mul_zero] using
    ((tendsto_rpow_neg_atTop hd).comp tendsto_natCast_atTop_atTop).const_mul
      ((2:ℝ)^(1+δ)*(1+1/δ))

theorem Cutoff.tail (h : Cutoff μ Z A H δ r) (ha : 0 < A) (hd : 0 < δ) :
    let Y := fun y => omitted A r H ∘ Z y
    IntegrableOn (fun u => √(uniformTail μ Y u)) (Ioi 0) ∧
      (∫ u in Ioi (0:ℝ), √(uniformTail μ Y u)) ≤ mass δ A := by
  intro Y
  obtain ⟨hi,he⟩ := power_integral (Nat.cast_pos.mpr ha) hd
  have hv : ∀ᵐ u ∂(volume.restrict (Ioi (0:ℝ))),
      √(uniformTail μ Y u) ≤ (2:ℝ)^(1+δ) * (max (A:ℝ) u)^(-(1+δ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hb : uniformTail μ Y u ≤ ((max (A:ℝ) u / 2)^(-(1+δ)))^2 :=
      ciSup_le fun y => h.omitted_bound ha hd u hu y
    apply (sqrt_le_sqrt hb).trans
    rw [sqrt_sq (by positivity),div_rpow (by positivity) (by positivity),
      rpow_neg (by positivity : (0:ℝ) ≤ 2),div_inv_eq_mul,mul_comm]
  have hf := hi.integrable.const_mul ((2:ℝ)^(1+δ))
  have hx := hf.mono_nonneg (f := fun u => √(uniformTail μ Y u))
    (uniformTail_antitone μ Y).measurable.sqrt.aestronglyMeasurable
    (ae_of_all _ fun _ => sqrt_nonneg _) hv
  refine ⟨hx,(integral_mono_ae hx hf hv).trans_eq ?_⟩
  rw [integral_const_mul,he,← mul_assoc,mass]

end
end KPZ.Trace
