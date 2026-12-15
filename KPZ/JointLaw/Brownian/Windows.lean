module

public import KPZ.JointLaw.Brownian.Harmonic

@[expose] public section

namespace KPZ.JointLaw.Branch

open MeasureTheory ProbabilityTheory Filter Real Set Topology
open scoped NNReal ENNReal
noncomputable section

open Profiles Drift

variable {σ : LineLaw} {z s t u v a b r d p q : ℝ} {m n : ℕ}

def barrier (x : Tri ℝ) : ℝ := max (x.2.1-x.1) (x.2.2-x.2.1)

@[fun_prop] theorem continuous_barrier : Continuous barrier := by unfold barrier;fun_prop

@[fun_prop] theorem continuous_pos (z t : ℝ) : Continuous (pos z t) :=
  (continuous_gap _ _).prodMap ((continuous_gap _ _).prodMap (continuous_gap _ _))

@[fun_prop] theorem continuous_time (z : ℝ) (ω : Tri Line) :
    Continuous (fun s => pos z s ω) := by
  rcases ω with ⟨f,g,h⟩
  simp only [pos,lift,Prod.map_apply,Drift.gap]
  fun_prop

def level (a z t : ℝ) (ω : Tri Line) := vandermonde a (pos z t ω)

@[fun_prop] theorem measurable_level (a z t : ℝ) : Measurable (level a z t) :=
  ((continuous_vandermonde _).comp (continuous_pos _ _)).measurable

theorem integrable_level (h : Brownian.Law σ 2) (a z : ℝ) (ht : 0 ≤ t) :
    Integrable (level a z t) (triple (σ : Measure Line)) := by
  have hi : Integrable (vandermonde a) (triple (normal t)) := by
    simpa only [zero_add] using (harmonic a t 0).1
  exact (pos_law h z ht).integrable_comp_of_integrable hi

theorem mean_level (h : Brownian.Law σ 2) (a z : ℝ) (ht : 0 ≤ t) :
    (∫ ω, level a z t ω ∂triple (σ : Measure Line)) = 16*a^3 := by
  exact (Jump.mean_map (pos_law h z ht) (continuous_vandermonde a).measurable).trans
    (by simpa [vandermonde,show 2*a*(2*a)*(4*a) = 16*a^3 by ring] using (harmonic a t 0).2)

theorem level_step (h : Brownian.Law σ 2) (a z : ℝ) (hs : 0 ≤ s) (hst : s ≤ t)
    {S : Set (Tri Line)} (hm : MeasurableSet S) (he : ∀ ω, past z s ω ∈ S ↔ ω ∈ S) :
    (∫ ω in S, level a z t ω ∂triple (σ : Measure Line)) =
      ∫ ω in S, level a z s ω ∂triple (σ : Measure Line) := by
  classical
  let F (p : Tri Line × Tri ℝ) := if p.1 ∈ S then vandermonde a (pos z s p.1 + p.2) else 0
  have hf : Measurable F := by
    unfold F
    exact Measurable.ite (hm.preimage measurable_fst)
      ((continuous_vandermonde _).measurable.comp (((continuous_pos _ _).measurable.comp
        measurable_fst).add measurable_snd)) measurable_const
  have hd := decompose h z hs hst
  have hk : F ∘ (fun ω => (past z s ω,step z s t ω)) = S.indicator (level a z t) := by
    ext ω
    simp only [Function.comp_apply,F,he,pos_past z hs le_rfl,indicator,level,← pos_add]
  have hi := (hd.integrable_comp hf.aestronglyMeasurable).mp
    (hk.symm ▸ (integrable_level h a z (hs.trans hst)).indicator hm)
  have hw := Jump.mean_map hd hf
  rw [integral_prod _ hi] at hw
  rw [← integral_indicator hm,← integral_indicator hm,← hk]
  simp only [Function.comp_apply]
  rw [hw,integral_map (measurable_lift (Jump.measurable_pin _ _)).aemeasurable
    hi.integral_prod_left.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with ω
  by_cases hω : ω ∈ S
  · simp only [F,he,hω,ite_true,indicator_of_mem hω,level,pos_past z hs le_rfl]
    exact (harmonic _ _ _).2
  simp [F,he,hω]

def window (a z t : ℝ) : Set (Tri Line) :=
  (fun ω => barrier (pos z t ω)) ⁻¹' Ioo a (2*a)

theorem window_open (a z t : ℝ) : IsOpen (window a z t) :=
  isOpen_Ioo.preimage (continuous_barrier.comp (continuous_pos _ _))

theorem level_nonneg {w : Tri Line} (h : barrier (pos z t w) ≤ 2*a) : 0 ≤ level a z t w := by
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp h
  unfold level vandermonde
  exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)

theorem finite_windows (h : Brownian.Law σ 2) (a z : ℝ) (ht : 0 ≤ t)
    (A : Finset ℝ) (hA : ∀ x ∈ A, x ∈ Icc 0 t) :
    0 ≤ ∫ ω in ⋃ x ∈ A, window a z x, level a z t ω ∂triple (σ : Measure Line) := by
  induction A using Finset.induction_on_max with
  | empty => simp
  | insert x A hx ih =>
    have hu := hA x (Finset.mem_insert_self _ _)
    have hv (y) (hy : y ∈ A) := hA y (Finset.mem_insert_of_mem hy)
    let S := ⋃ y ∈ A, window a z y
    let C := window a z x \ S
    have hm : MeasurableSet C := (window_open _ _ _).measurableSet.diff
      (isOpen_biUnion fun _ _ => window_open _ _ _).measurableSet
    have he (ω : Tri Line) : past z x ω ∈ C ↔ ω ∈ C := by
      have hh (y) (hy : y ∈ Icc 0 x) :
          past z x ω ∈ window a z y ↔ ω ∈ window a z y := by
        simp only [window,mem_preimage,pos_past z hy.1 hy.2]
      simp only [C,S,Set.mem_sdiff,mem_iUnion,exists_prop,hh x (right_mem_Icc.mpr hu.1)]
      exact and_congr_right fun _ => not_congr (exists_congr fun y =>
        and_congr_right fun hy => hh y ⟨(hv y hy).1,(hx y hy).le⟩)
    have hf : (⋃ y ∈ insert x A, window a z y) = S ∪ C := by
      simp [C,S,Set.union_comm]
    have hi := integrable_level h a z ht
    rw [hf,setIntegral_union Set.disjoint_sdiff_right hm hi.integrableOn hi.integrableOn,
      level_step h a z hu.1 hu.2 hm he]
    exact add_nonneg (ih hv) (setIntegral_nonneg hm fun _ hw => level_nonneg hw.1.2.le)

def survives (a z t : ℝ) : Set (Tri Line) :=
  {ω | ∀ s ∈ Icc 0 t, barrier (pos z s ω) ≤ a}

theorem measurable_survives (a z t : ℝ) : MeasurableSet (survives a z t) := by
  apply IsClosed.measurableSet
  simp only [survives,ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le (continuous_barrier.comp (continuous_pos _ _)) continuous_const

theorem fail_eq (ha : 0 < a) (z t : ℝ) :
    (survives a z t)ᶜ = ⋃ s ∈ Icc 0 t, window a z s := by
  ext ω
  simp only [survives,mem_compl_iff,mem_ofPred_eq,mem_iUnion,exists_prop]
  constructor
  · intro h
    push Not at h
    obtain ⟨x,hx,hv⟩ := h
    let f (s : ℝ) := barrier (pos z s ω)
    have hf : Continuous f := continuous_barrier.comp (continuous_time z ω)
    have he : f 0 = 0 := by simp [f,barrier,pos,lift,Drift.gap]
    obtain ⟨y,hy,hy'⟩ := exists_between (lt_min hv (show a < 2*a by linarith))
    obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc hx.1 hf.continuousOn
      (show y ∈ Icc (f 0) (f x) from ⟨by linarith,(lt_min_iff.mp hy').1.le⟩)
    refine ⟨s,⟨hs.1,hs.2.trans hx.2⟩,?_⟩
    change f s ∈ Ioo a (2*a)
    rw [hs']
    exact ⟨hy,(lt_min_iff.mp hy').2⟩
  rintro ⟨s,hs,hh⟩ he
  exact hh.1.not_ge (he s hs)

theorem survive_mean (h : Brownian.Law σ 2) (ha : 0 < a) (z : ℝ) (ht : 0 ≤ t) :
    (∫ ω in survives a z t, level a z t ω ∂triple (σ : Measure Line)) ≤ 16*a^3 := by
  have hs := measurable_survives a z t
  have hi := integrable_level h a z ht
  suffices 0 ≤ ∫ ω in (survives a z t)ᶜ, level a z t ω ∂triple (σ : Measure Line) by
    rwa [setIntegral_compl hs hi,mean_level h a z ht,sub_nonneg] at this
  rw [fail_eq ha]
  obtain ⟨T,hT,hc,he⟩ := TopologicalSpace.isOpen_biUnion_countable (Icc 0 t) (window a z)
    (fun _ _ => window_open _ _ _)
  let _ := hc.to_subtype
  let S (A : Finset T) := ⋃ x ∈ A, window a z x.val
  have hu : (⋃ A, S A) = ⋃ x ∈ T, window a z x := by
    ext ω
    simp only [S,mem_iUnion,exists_prop]
    constructor
    · rintro ⟨A,x,_,hx⟩
      exact ⟨x.val,x.property,hx⟩
    rintro ⟨x,hx,hω⟩
    exact ⟨{⟨x,hx⟩},⟨x,hx⟩,Finset.mem_singleton_self _,hω⟩
  have hm (A) : MeasurableSet (S A) :=
    (isOpen_biUnion fun _ _ => window_open _ _ _).measurableSet
  have hm' : Monotone S := by
    intro A B hAB ω hω
    obtain ⟨x,hx,hω⟩ := mem_iUnion₂.mp hω
    exact mem_biUnion (hAB hx) hω
  rw [← he,← hu]
  apply ge_of_tendsto (tendsto_setIntegral_of_monotone hm hm' hi.integrableOn)
  filter_upwards with A
  have hh := finite_windows h a z ht (A.image Subtype.val) (by
    intro x hx
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
    exact hT y.property)
  simpa [S] using hh

end
end KPZ.JointLaw.Branch
