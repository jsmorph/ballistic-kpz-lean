module

public import KPZ.Jump.Move.Slide

@[expose] public section

namespace KPZ.Jump

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Comparison.Endpoint Set
open ProbabilityTheory Spatial

variable {F : Passage} {ν : FieldLaw} {σ : LineLaw} {τ : Time} {w : Pair} {f g : Line}
  {a b c d e l p q r s t u v x y z α β δ ε η : ℝ}
  {B C D H K L M N Q R U X Y Z : ℝ} {A T V : ℝ≥0} {i j n m k : ℕ}
open Response (NormBound)

theorem pin_gap_indep (h : Brownian.Law σ V) (hx : a ≤ x) (hy : x ≤ b) :
    IndepFun (pin a x) (Drift.gap x b) (σ : Measure Line) := by
  have hi := independent h (a := ![a,x]) (b := ![x,b])
    (by intro i;fin_cases i;exact hx;exact hy)
    (by intro i j hij;fin_cases i <;> fin_cases j <;> simp at hij ⊢)
  have hg : Drift.gap x b = (fun f : Line => f b) ∘ pin x b := by
    funext f
    exact (pin_inside (right_mem_Icc.mpr hy) f).symm
  rw [hg]
  exact (hi.indepFun (show (0:Fin 2) ≠ 1 by decide)).comp measurable_id
    (continuous_eval_const _).measurable

theorem half_positive (h : Brownian.Law σ V) (x b : ℝ) :
    1/2 ≤ (σ : Measure Line).real (Drift.gap x b ⁻¹' Ici 0) := by
  let A := Drift.gap x b ⁻¹' Ici 0
  have ha : MeasurableSet A := measurableSet_Ici.preimage (continuous_gap _ _).measurable
  have he : A ∪ (fun f : Line => -f) ⁻¹' A = univ := by
    ext f
    simp only [A,mem_union,mem_preimage,mem_Ici,Drift.gap,ContinuousMap.neg_apply,mem_univ,iff_true]
    rcases le_total (f x) (f b) with hx|hx
    · exact Or.inl (by linarith)
    exact Or.inr (by linarith)
  have hi := measureReal_union_le (μ := (σ : Measure Line)) A ((fun f : Line => -f) ⁻¹' A)
  rw [he,probReal_univ,(Flat.neg_law h).measureReal_preimage ha.nullMeasurableSet] at hi
  change 1/2 ≤ (σ : Measure Line).real A
  linarith

def up (a r x : ℝ) := {f : Line | r < f x - f a}

theorem up_open (a r x : ℝ) : IsOpen (up a r x) :=
  isOpen_lt continuous_const ((continuous_eval_const x).sub (continuous_eval_const a))

private theorem reflection_step (h : Brownian.Law σ V)
    (hx : x ∈ Icc a b) {S : Set Line} (hm : MeasurableSet S)
    (hp : pin a x ⁻¹' S = S) (hu : S ⊆ up a r x) :
    (σ : Measure Line).real S ≤ 2*(σ : Measure Line).real (S ∩ up a r b) := by
  have hi := (pin_gap_indep h hx.1 hx.2).measure_inter_preimage_eq_mul
    S (Ici 0) hm measurableSet_Ici
  rw [hp] at hi
  have hj : S ∩ Drift.gap x b ⁻¹' Ici 0 ⊆ S ∩ up a r b := by
    rintro f ⟨hs,hf⟩
    refine ⟨hs,?_⟩
    have ht : r < f x-f a := hu hs
    change 0 ≤ f b-f x at hf
    change r < f b-f a
    linarith
  have he := measureReal_mono (μ := (σ : Measure Line)) hj
  rw [measureReal_def,hi,ENNReal.toReal_mul] at he
  have hh := mul_le_mul_of_nonneg_left (half_positive h x b)
    (measureReal_nonneg (μ := (σ : Measure Line)) (s := S))
  unfold Measure.real at *
  linarith

theorem finite_reflection (h : Brownian.Law σ V) (r : ℝ) (s : Finset ℝ)
    (hs : ∀ x ∈ s, x ∈ Icc a b) :
    (σ : Measure Line).real (⋃ x ∈ s, up a r x) ≤
      2*(σ : Measure Line).real ((⋃ x ∈ s, up a r x) ∩ up a r b) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert x s hx ih =>
    have hx' := hs x (Finset.mem_insert_self _ _)
    have hs' (y) (hy : y ∈ s) := hs y (Finset.mem_insert_of_mem hy)
    let A := ⋃ y ∈ s, up a r y
    let S := up a r x \ A
    have hm : MeasurableSet S := (up_open _ _ _).measurableSet.diff
      (isOpen_biUnion fun _ _ => up_open _ _ _).measurableSet
    have he (f : Line) (y : ℝ) (hy : y ∈ Icc a x) :
        pin a x f ∈ up a r y ↔ f ∈ up a r y := by
      simp [up,pin_inside hy,pin_inside (left_mem_Icc.mpr hx'.1)]
    have hp : pin a x ⁻¹' S = S := by
      ext f
      simp only [S,A,mem_preimage,Set.mem_sdiff,mem_iUnion,exists_prop,
        he f x (right_mem_Icc.mpr hx'.1)]
      have hh (y) (hy : y ∈ s) := he f y ⟨(hs' y hy).1,(hx y hy).le⟩
      exact and_congr_right fun _ => not_congr (exists_congr fun y => and_congr_right (hh y))
    have hu := reflection_step h hx' hm hp (show S ⊆ up a r x from sdiff_subset)
    have hv : (⋃ y ∈ insert x s, up a r y) = A ∪ S := by
      simp [S,A,Set.union_comm]
    have hd : Disjoint A S := Set.disjoint_sdiff_right
    rw [hv,measureReal_union (μ := (σ : Measure Line)) hd hm (measure_ne_top _ _) (measure_ne_top _ _),union_inter_distrib_right,
      measureReal_union (μ := (σ : Measure Line)) (hd.mono inter_subset_left inter_subset_left)
        (hm.inter (up_open _ _ _).measurableSet) (measure_ne_top _ _) (measure_ne_top _ _),mul_add]
    exact add_le_add (ih hs') hu

theorem reflection (h : Brownian.Law σ V) (a b r : ℝ) :
    (σ : Measure Line).real (⋃ x ∈ Icc a b, up a r x) ≤ 2*(σ : Measure Line).real (up a r b) := by
  have ho : IsOpen (⋃ x ∈ Icc a b, up a r x) := isOpen_biUnion fun _ _ => up_open _ _ _
  rw [measureReal_def,← ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity),
    ho.measurableSet.measure_eq_iSup_isCompact]
  refine iSup_le fun K => iSup_le fun hK => iSup_le fun hc => ?_
  obtain ⟨S,hS,hf,he⟩ := hc.elim_finite_subcover_image
    (fun x _ => up_open a r x) hK
  have hi := finite_reflection h r hf.toFinset (fun x hx => hS (hf.mem_toFinset.mp hx))
  have hi' := hi.trans (mul_le_mul_of_nonneg_left
    (measureReal_mono inter_subset_right (measure_ne_top _ _)) (by norm_num))
  rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)]
  apply le_trans _ hi'
  exact measureReal_mono (by simpa only [hf.mem_toFinset] using he) (measure_ne_top _ _)

end
end KPZ.Jump
