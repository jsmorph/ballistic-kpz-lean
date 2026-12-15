module

public import KPZ.JointLaw.Brownian.Survival

@[expose] public section

namespace KPZ.JointLaw.Branch

open MeasureTheory ProbabilityTheory Filter Real Set Topology
open scoped NNReal ENNReal
noncomputable section

open Profiles Drift

variable {σ : LineLaw} {z s t u v a b r d p q : ℝ} {m n : ℕ}

open Comparison.Endpoint

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {μ : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem fiber_real {S : Set (Ω × Ξ)} (hm : MeasurableSet S) :
    (μ.prod ν).real S = ∫ x, ν.real (Prod.mk x ⁻¹' S) ∂μ := by
  have hi : Integrable (S.indicator (1 : Ω × Ξ → ℝ)) (μ.prod ν) :=
    (integrable_const (1:ℝ)).indicator hm
  rw [← integral_indicator_one hm,integral_prod _ hi]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have hp : MeasurableSet (Prod.mk x ⁻¹' S) := hm.preimage (measurable_const.prodMk measurable_id)
  dsimp only
  rw [← integral_indicator_one hp]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  by_cases h : (x,y) ∈ S <;> simp [h]

theorem fiber_integrable {S : Set (Ω × Ξ)} (hm : MeasurableSet S) :
    Integrable (fun x => ν.real (Prod.mk x ⁻¹' S)) μ := by
  refine (integrable_const (1 : ℝ)).mono' ?_ ?_
  · exact (measurable_measure_prodMk_left hm).ennreal_toReal.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
  exact measureReal_le_one

def Inflates (μ : Measure Ω) (f : Ω → Ω) (δ : ℝ) : Prop :=
  ∀ S, MeasurableSet S → μ.real (f ⁻¹' S) ≤ exp 1 * μ.real S + δ

theorem Inflates.snd {f : Ξ → Ξ} (hf : Inflates ν f d) (hm : Measurable f)
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    Inflates (μ.prod ν) (Prod.map id f) d := by
  intro S hs
  have hu := hs.preimage (measurable_id.prodMap hm)
  rw [fiber_real hu,fiber_real hs,← integral_const_mul]
  have hi := (fiber_integrable (μ := μ) (ν := ν) hs).const_mul (exp 1)
  have he : ∀ x, ν.real (Prod.mk x ⁻¹' (Prod.map id f ⁻¹' S)) ≤
      exp 1 * ν.real (Prod.mk x ⁻¹' S) + d := fun x =>
    hf _ (hs.preimage (measurable_const (a := x) |>.prodMk measurable_id))
  apply (integral_mono (fiber_integrable hu) (hi.add (integrable_const d)) he).trans
  erw [integral_add hi (integrable_const d)]
  simp

theorem Inflates.fst {f : Ω → Ω} (hf : Inflates μ f d) (hm : Measurable f)
    (ν : Measure Ξ) [IsProbabilityMeasure ν] :
    Inflates (μ.prod ν) (Prod.map f id) d := by
  intro S hs
  have hw : MeasurePreserving Prod.swap (ν.prod μ) (μ.prod ν) := Measure.measurePreserving_swap
  rw [← hw.measureReal_preimage (hs.preimage (hm.prodMap measurable_id)).nullMeasurableSet,
    ← hw.measureReal_preimage hs.nullMeasurableSet]
  exact hf.snd hm ν _ (hs.preimage measurable_swap)

def bump (z t p : ℝ) (f : Line) := f + Drift.segment (z-t) z p

@[fun_prop] theorem measurable_bump (z t p : ℝ) : Measurable (bump z t p) :=
  measurable_id.add_const _

theorem bump_gap (z p : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (f : Line) :
    Drift.gap (z-s) z (bump z t p f) = Drift.gap (z-s) z f + p*s := by
  simp only [Drift.gap,bump,ContinuousMap.add_apply,Drift.segment_apply,
    max_eq_left (show z-t ≤ z by linarith),min_self,max_eq_left (show z-t ≤ z-s by linarith),
    min_eq_left (show z-s ≤ z by linarith)]
  ring

theorem bump_bound (h : Brownian.Law σ 2) (z : ℝ) (ht : 0 < t) (hu : 1 ≤ u)
    (hp : |p| * √t * u ≤ 1) :
    Inflates (σ : Measure Line) (bump z t p) (4*exp 1*exp (-u)) := by
  intro S hs
  let D := density 2 (z-t) z p
  let A := S ∩ D ⁻¹' Iic (exp 1)
  have hm : MeasurableSet A := hs.inter (measurableSet_Iic.preimage
    (continuous_density _ _ _ _).measurable)
  let R := {f : Line | ¬∀ x ∈ Icc (z-t) (z-t+t), |f x-f (z-t)| ≤ √t*u}
  have hr : (σ : Measure Line).real R ≤ 4*exp 1*exp (-u) := Jump.local_oscillation h _ _ ht
  have he : bump z t p ⁻¹' S ⊆ bump z t p ⁻¹' A ∪ R := by
    intro f hf
    refine or_iff_not_imp_right.mpr fun hw => ⟨hf,?_⟩
    have hi := not_not.mp hw z (by constructor <;> linarith)
    have h₁ := mul_le_mul_of_nonneg_left hi (abs_nonneg p)
    have h₂ := (le_abs_self (p*Drift.gap (z-t) z f)).trans_eq (abs_mul _ _)
    have h₃ : |p| * √t ≤ 1 := (le_mul_of_one_le_right (by positivity) hu).trans hp
    have h₄ := pow_le_pow_left₀ (by positivity) h₃ 2
    rw [mul_pow,sq_abs,sq_sqrt ht.le] at h₄
    change D (bump z t p f) ≤ exp 1
    rw [show D = density 2 (z-t) z p from rfl,density,bump_gap z p ht.le le_rfl,
      exp_le_exp,NNReal.coe_ofNat]
    unfold Drift.gap at *
    linarith only [h₁,h₂,h₄,hp]
  apply le_trans ((measureReal_mono he).trans (measureReal_union_le _ _))
  refine add_le_add ?_ hr
  rw [← integral_indicator_one (hm.preimage (measurable_bump _ _ _))]
  have heq (f : Line) : (bump z t p ⁻¹' A).indicator (1 : Line → ℝ) f =
      A.indicator 1 (bump z t p f) := by by_cases h : bump z t p f ∈ A <;> simp [h]
  simp_rw [heq]
  unfold bump
  rw [cameron_formula h (by norm_num) (show z-t < z by linarith) p (F := A.indicator 1)
    (measurable_const.indicator hm)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (measureReal_mono (show A ⊆ S from
    inter_subset_left)) (exp_pos 1).le)
  rw [← integral_indicator_one hm,← integral_const_mul]
  apply integral_mono_of_nonneg _
    (((integrable_const (1:ℝ)).indicator hm).const_mul (exp 1))
  · filter_upwards with f
    by_cases h : f ∈ A
    · exact mul_le_mul_of_nonneg_right h.2 (indicator_nonneg (fun _ _ => zero_le_one) f)
    simp [h]
  filter_upwards with f
  exact mul_nonneg (density_pos _ _ _ _ _).le (indicator_nonneg (fun _ _ => zero_le_one) f)

def leftTest (a d z t : ℝ) : Set (Tri Line) :=
  {ω | ∀ s ∈ Icc 0 t, barrier (pos z s ω) ≤ a+d*s}

theorem leftTest_measurable (a d z t : ℝ) : MeasurableSet (leftTest a d z t) := by
  apply IsClosed.measurableSet
  simp only [leftTest,ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le (continuous_barrier.comp (continuous_pos _ _)) continuous_const

theorem leftTest_bound (h : Brownian.Law σ 2) (ha : 0 < a) (z : ℝ)
    (ht : 0 < t) (hu : 1 ≤ u) (hd : 0 ≤ d) (hh : d*√t*u ≤ 1) :
    (triple (σ : Measure Line)).real (leftTest a d z t) ≤
      exp 2 * (16777216*a^3/(√t)^3 + 8*exp (-u)) := by
  let μ := (σ : Measure Line)
  let F := Prod.map (bump z t d) (id : Line × Line → Line × Line)
  let G := Prod.map (id : Line → Line) (Prod.map (id : Line → Line) (bump z t (-d)))
  have hf := (bump_bound h z ht hu (show |d| * √t*u ≤ 1 by rwa [abs_of_nonneg hd])).fst
    (measurable_bump _ _ _) (μ.prod μ)
  have hm : Measurable G := measurable_id.prodMap
    (measurable_id.prodMap (measurable_bump _ _ _))
  have hg := bump_bound h z ht hu (show |-d| * √t*u ≤ 1 by rwa [abs_neg,abs_of_nonneg hd])
  have hg' := (hg.snd (measurable_bump _ _ _) μ).snd
    (measurable_id.prodMap (measurable_bump _ _ _)) μ
  have he : leftTest a d z t ⊆ F ⁻¹' (G ⁻¹' survives a z t) := by
    intro ω hω s hs
    have h₀ := hω s hs
    change barrier (pos z s (G (F ω))) ≤ a
    simp only [barrier,pos,lift,F,G,Prod.map_fst,Prod.map_snd,id_eq,
      bump_gap z _ hs.1 hs.2,max_le_iff] at h₀ ⊢
    constructor <;> linarith
  have hs := measurable_survives a z t
  apply le_trans ((measureReal_mono he).trans (hf _ (hs.preimage hm)))
  apply le_trans (add_le_add_left (mul_le_mul_of_nonneg_left (hg' _ hs)
    (exp_pos 1).le) _)
  apply le_trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (add_le_add_left (mul_le_mul_of_nonneg_left (survival h ha z ht)
      (exp_pos 1).le) _) (exp_pos 1).le) _)
  rw [show exp 2 = exp 1 * exp 1 by rw [← exp_add];norm_num]
  have hi := mul_le_mul_of_nonneg_right (one_le_exp (by norm_num : (0:ℝ) ≤ 1))
    (show 0 ≤ exp 1 * exp (-u) by positivity)
  linarith only [hi]

end
end KPZ.JointLaw.Branch
