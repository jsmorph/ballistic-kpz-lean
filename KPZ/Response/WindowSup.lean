module

public import KPZ.Response.GradientMoment
public import KPZ.Response.TailMoments

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open scoped ENNReal

variable {Ω : Type*} {F : ℤ → Ω → ℝ} {R : ℕ} {A B d : ℝ}

def windowSup (F : ℤ → Ω → ℝ) (R : ℕ) (x : Ω) : ℝ :=
  (window 0 R).sup' ⟨0,by simp [mem_window]⟩ fun i => |F i x|

theorem windowSup_le (F : ℤ → Ω → ℝ) (x : Ω)
    (h : ∀ i ∈ window 0 R, |F i x| ≤ A) : windowSup F R x ≤ A :=
  (Finset.sup'_le_iff _ _).mpr h

theorem le_windowSup (F : ℤ → Ω → ℝ) {i : ℤ} (hi : i ∈ window 0 R) (x : Ω) :
    |F i x| ≤ windowSup F R x := Finset.le_sup' (fun j => |F j x|) hi

theorem windowSup_nonneg (F : ℤ → Ω → ℝ) (R : ℕ) (x : Ω) : 0 ≤ windowSup F R x :=
  (abs_nonneg _).trans (le_windowSup F (i := 0) (by simp [mem_window]) x)

variable [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}

theorem measurable_windowSup (h : ∀ i, Measurable (F i)) (R : ℕ) :
    Measurable (windowSup F R) := by
  have hR : (window 0 R).Nonempty := ⟨0,by simp [mem_window]⟩
  have h' := Finset.measurable_sup' hR (f := fun i x => |F i x|)
    (fun i _ => continuous_abs.measurable.comp (h i))
  convert h' using 1
  funext x
  simp only [windowSup,Finset.sup'_apply]

theorem windowSup_measure [IsFiniteMeasure μ] (R : ℕ)
    (h : ∀ i ∈ window 0 R, μ.real {x | A < |F i x|} ≤ B) :
    μ.real {x | A < windowSup F R x} ≤ (window 0 R).card * B := by
  apply le_trans _ ((measureReal_biUnion_finset_le (μ := μ) (window 0 R)
    (fun i => {x | A < |F i x|})).trans ?_)
  · apply measureReal_mono _ (measure_ne_top _ _)
    intro x hx
    by_contra hn
    apply not_lt.mpr (windowSup_le F x ?_) hx
    exact fun i hi => le_of_not_gt fun he => hn (Set.mem_biUnion hi he)
  · simpa using Finset.sum_le_sum h

theorem windowSup_norm {p : ℝ≥0∞} (hp : 1 ≤ p) (hm : ∀ i, Measurable (F i))
    (h : ∀ i, NormBound μ (F i) p B) (R : ℕ) :
    NormBound μ (windowSup F R) p ((window 0 R).card * B) := by
  apply (NormBound.finset_sum hp (fun i => (h i).abs) (window 0 R)).mono_ae
    (measurable_windowSup hm R).aestronglyMeasurable
  apply ae_of_all
  intro x
  rw [abs_of_nonneg (windowSup_nonneg _ _ _)]
  apply le_trans _ (le_abs_self _)
  exact windowSup_le _ _ fun _ hi => Finset.single_le_sum (fun j _ => abs_nonneg (F j x)) hi

theorem NormBound.on_small_event [IsProbabilityMeasure μ] (h : NormBound μ X 8 B) (hm : Measurable X)
    (hA : 0 ≤ A) (hd : 0 ≤ d) (he : μ.real {x | A < |X x|} ≤ d^8) :
    NormBound μ X 4 (A+d*B) := by
  let E := {x | A < |X x|}
  have hE : MeasurableSet E := measurableSet_lt measurable_const (continuous_abs.measurable.comp hm)
  have hi : NormBound μ (E.indicator fun _ => (1:ℝ)) 8 d := by
    refine ⟨(memLp_const _).indicator hE.nullMeasurableSet,?_⟩
    rw [← toReal_eLpNorm,eLpNorm_indicator_const hE.nullMeasurableSet
      (by norm_num) (by norm_num),eNorm_one,one_mul,← ENNReal.toReal_rpow]
    norm_num
    apply (rpow_le_rpow measureReal_nonneg he (by positivity)).trans_eq
    rw [← rpow_natCast_mul hd]
    norm_num
  have hc : NormBound μ (fun _ => A) 4 A := by
    refine ⟨memLp_const _,?_⟩
    rw [lpNorm_const (by norm_num) (NeZero.ne _),Real.norm_of_nonneg hA,
      probReal_univ,Real.one_rpow,mul_one]
  have hh : ENNReal.HolderTriple 8 8 4 := by
    constructor
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num
  apply (hc.add (hi.mul h.abs) (by norm_num)).mono_ae hm.aestronglyMeasurable
  apply ae_of_all
  intro x
  simp only [Pi.add_apply,Pi.mul_apply]
  apply le_trans _ (le_abs_self _)
  by_cases hx : x ∈ E
  · rw [Set.indicator_of_mem hx,one_mul]
    exact le_add_of_nonneg_left hA
  · rw [Set.indicator_of_notMem hx,zero_mul,add_zero]
    exact le_of_not_gt hx

end Response

end
end KPZ
