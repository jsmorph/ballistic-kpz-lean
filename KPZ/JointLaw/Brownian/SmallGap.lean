module

public import KPZ.JointLaw.Brownian.Windows

@[expose] public section

namespace KPZ.JointLaw.Branch

open MeasureTheory ProbabilityTheory Filter Real Set Topology
open scoped NNReal ENNReal
noncomputable section

open Profiles Drift

variable {σ : LineLaw} {z s t u v a b r d p q : ℝ} {m n : ℕ}

theorem slice_le {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S : Set (Ω × Ξ)} (hm : MeasurableSet S) {A : Set Ω} (ha : MeasurableSet A)
    (he : ∀ x ∈ S, x.1 ∈ A) (hb : ∀ x ∈ A, ν.real (Prod.mk x ⁻¹' S) ≤ b) :
    (μ.prod ν).real S ≤ μ.real A * b := by
  have hi : Integrable (S.indicator (1 : Ω × Ξ → ℝ)) (μ.prod ν) :=
    (integrable_const (1:ℝ)).indicator hm
  rw [← integral_indicator_one hm,integral_prod _ hi,← smul_eq_mul,
    ← integral_indicator_const b ha]
  apply integral_mono hi.integral_prod_left ((integrable_const b).indicator ha)
  intro x
  change (∫ y, S.indicator 1 (x,y) ∂ν) ≤ A.indicator (fun _ => b) x
  by_cases hx : x ∈ A
  · rw [indicator_of_mem hx]
    have hp := hm.preimage (measurable_const (a := x) |>.prodMk (measurable_id (α := Ξ)))
    have hh := hb x hx
    have hm' : MeasurableSet (Prod.mk x ⁻¹' S) := hp
    rw [← integral_indicator_one hm'] at hh
    have hxy (y : Ξ) : S.indicator (1 : Ω × Ξ → ℝ) (x,y) =
        (Prod.mk x ⁻¹' S).indicator 1 y := by
      by_cases h : (x,y) ∈ S <;> simp [h]
    simp_rw [hxy]
    exact hh
  rw [indicator_of_notMem hx]
  have hxy (y : Ξ) : (x,y) ∉ S := fun hi => hx (he _ hi)
  simp [hxy]

theorem slice_uniform {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S : Set (Ω × Ξ)} (hm : MeasurableSet S) (hb : ∀ x, ν.real (Prod.mk x ⁻¹' S) ≤ b) :
    (μ.prod ν).real S ≤ b := by
  simpa using slice_le (μ := μ) (ν := ν) hm MeasurableSet.univ (fun _ _ => mem_univ _)
    (fun x _ => hb x)

theorem small_gap (ht : 0 < t) (x : ℝ) :
    (normal t).real (Icc (x - √t/32) x) ≤ 1/32 := by
  have hs := sqrt_pos.mpr ht
  have hv : (2*t.toNNReal : ℝ≥0) ≠ 0 := (mul_pos (by norm_num) (toNNReal_pos.mpr ht)).ne'
  have hd (y : ℝ) : gaussianPDFReal 0 (2*t.toNNReal) y ≤ 1/√t := by
    rw [gaussianPDFReal]
    apply le_trans (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_))
    · rw [← one_div]
      apply one_div_le_one_div_of_le hs (Real.sqrt_le_sqrt ?_)
      rw [NNReal.coe_mul,NNReal.coe_ofNat,Real.coe_toNNReal _ ht.le]
      nlinarith only [ht,mul_le_mul_of_nonneg_right Real.two_le_pi ht.le]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  rw [measureReal_def,gaussianReal_apply_eq_integral _ hv,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  apply le_trans (setIntegral_mono_on (integrable_gaussianPDFReal _ _).integrableOn
    (integrableOn_const isCompact_Icc.measure_ne_top) measurableSet_Icc (fun y _ => hd y))
  rw [setIntegral_const,Real.volume_real_Icc_of_le (by linarith),smul_eq_mul]
  field_simp
  linarith

theorem pair_gap (ht : 0 < t) (x : ℝ) :
    ((normal t).prod (normal t)).real {w | w.2-w.1 ∈ Icc (x-√t/32) x} ≤ 1/32 := by
  apply slice_uniform (measurableSet_Icc.preimage (measurable_snd.sub measurable_fst))
  intro c
  apply le_trans _ (small_gap ht (x+c))
  refine measureReal_mono ?_
  rintro y ⟨ha,hb⟩
  change x-√t/32 ≤ y-c at ha
  change y-c ≤ x at hb
  exact ⟨by linarith,by linarith⟩

def thin (a t : ℝ) : Set (Tri ℝ) := barrier ⁻¹' Icc (2*a - √t/32) (2*a)

theorem thin_measurable (a t : ℝ) : MeasurableSet (thin a t) :=
  measurableSet_Icc.preimage continuous_barrier.measurable

theorem thin_step (a : ℝ) (ht : 0 < t) (x : Tri ℝ) :
    (triple (normal t)).real {w | x+w ∈ thin a t} ≤ 1/16 := by
  let S (c : ℝ) := {w : ℝ × ℝ | w.2-w.1 ∈ Icc (c-√t/32) c}
  have hm (c : ℝ) : MeasurableSet (S c) :=
    measurableSet_Icc.preimage (measurable_snd.sub measurable_fst)
  let proj (w : Tri ℝ) := (w.1,w.2.1)
  have h₁ : MeasurePreserving proj (triple (normal t)) ((normal t).prod (normal t)) :=
    (MeasurePreserving.id _).prod measurePreserving_fst
  have h₂ : MeasurePreserving (@Prod.snd ℝ (ℝ × ℝ)) (triple (normal t))
      ((normal t).prod (normal t)) := measurePreserving_snd
  let c := 2*a - x.2.1 + x.1
  let d := 2*a - x.2.2 + x.2.1
  have hu : {w | x+w ∈ thin a t} ⊆ proj ⁻¹' S c ∪ Prod.snd ⁻¹' S d := by
    intro w hw
    change barrier (x+w) ∈ Icc _ _ at hw
    simp only [mem_Icc,barrier,Prod.fst_add,Prod.snd_add,max_le_iff,le_max_iff] at hw
    simp only [mem_union,mem_preimage,proj,S,mem_ofPred_eq,mem_Icc,c,d]
    rcases hw.1 with hl|hr
    · left; constructor <;> linarith
    right; constructor <;> linarith
  apply le_trans ((measureReal_mono hu).trans (measureReal_union_le _ _))
  rw [h₁.measureReal_preimage (hm _).nullMeasurableSet,
    h₂.measureReal_preimage (hm _).nullMeasurableSet]
  exact (add_le_add (pair_gap ht c) (pair_gap ht d)).trans (by norm_num)

end
end KPZ.JointLaw.Branch
