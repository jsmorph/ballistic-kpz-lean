module

public import KPZ.Jump.Association.Finite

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

namespace Association

variable {A₀ B₀ : ℝ → Set Line} {S T₀ : Set ℝ} {μ : Measure Line} [IsProbabilityMeasure μ]

theorem approximate (μ : Measure Line) [IsProbabilityMeasure μ]
    (hA : ∀ y, IsClosed (A₀ y)) (S : Set ℝ) (he : 0 < ε) :
    ∃ F : Finset ℝ, (F : Set ℝ) ⊆ S ∧
      μ.real (⋂ y ∈ F, A₀ y) ≤ μ.real (⋂ y ∈ S, A₀ y)+ε := by
  have hm : MeasurableSet (⋂ y ∈ S, A₀ y) :=
    (isClosed_biInter fun y _ => hA y).measurableSet
  obtain ⟨K,hk,hc,hp⟩ := hm.compl.exists_isCompact_lt_add (measure_ne_top μ _)
    (ENNReal.ofReal_pos.mpr he).ne'
  rw [compl_iInter₂] at hk
  obtain ⟨T,hT,hf,ht⟩ := hc.elim_finite_subcover_image (fun y _ => (hA y).isOpen_compl) hk
  have hv : K ⊆ (⋂ y ∈ hf.toFinset, A₀ y)ᶜ := by
    rw [compl_iInter₂]
    simpa only [hf.mem_toFinset] using ht
  have h₁ := (ENNReal.toReal_lt_toReal (measure_ne_top _ _)
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,ENNReal.ofReal_ne_top⟩)).mpr hp
  rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal he.le,
    ← measureReal_def,← measureReal_def,measureReal_compl hm,probReal_univ] at h₁
  have h₂ := measureReal_mono (μ := μ) hv (measure_ne_top _ _)
  have hm' : MeasurableSet (⋂ y ∈ hf.toFinset, A₀ y) :=
    (isClosed_biInter fun y _ => hA y).measurableSet
  rw [measureReal_compl hm',probReal_univ] at h₂
  exact ⟨hf.toFinset,by simpa using hT,by linarith⟩

def Opposed (x : ℝ) (A B : ℝ → Set Line) :=
  ∀ y (f g : Line), f y-f x ≤ g y-g x →
    (g ∈ A y → f ∈ A y) ∧ (f ∈ B y → g ∈ B y)

private theorem one_test {S : Set Line} (hS : MeasurableSet S) :
    Test 1 (S.indicator (1 : Line → ℝ)) := by
  refine ⟨measurable_const.indicator hS,fun x => ?_⟩
  by_cases hx : x ∈ S <;> simp [hx]

private theorem indicator_le {S : Set Line} {f g : Line} (h : f ∈ S → g ∈ S) :
    S.indicator (1 : Line → ℝ) f ≤ S.indicator (1 : Line → ℝ) g := by
  by_cases hf : f ∈ S
  · simp [hf,h hf]
  by_cases hg : g ∈ S <;> simp [hf,hg]

theorem finite_sets (h : Brownian.Law σ V)
    (hA : ∀ y, IsClosed (A₀ y)) (hB : ∀ y, IsClosed (B₀ y)) (ho : Opposed x A₀ B₀)
    (F G : Finset ℝ) :
    (σ : Measure Line).real ((⋂ y ∈ F, A₀ y) ∩ (⋂ y ∈ G, B₀ y)) ≤
      (σ : Measure Line).real (⋂ y ∈ F, A₀ y)*(σ : Measure Line).real (⋂ y ∈ G, B₀ y) := by
  let A := ⋂ y ∈ F, A₀ y
  let B := ⋂ y ∈ G, B₀ y
  have ha : MeasurableSet A := (isClosed_biInter fun _ _ => hA _).measurableSet
  have hb : MeasurableSet B := (isClosed_biInter fun _ _ => hB _).measurableSet
  have he (f g : Line) (hfg : Ordered x (F ∪ G) f g) :
      (g ∈ A → f ∈ A) ∧ (f ∈ B → g ∈ B) := by
    refine ⟨fun hg => mem_biInter fun y hy => ?_,fun hf => mem_biInter fun y hy => ?_⟩
    · exact (ho y _ _ (hfg y (Finset.mem_union_left G hy))).1 (mem_iInter₂.mp hg y hy)
    exact (ho y _ _ (hfg y (Finset.mem_union_right F hy))).2 (mem_iInter₂.mp hf y hy)
  have hi := finite h x (F ∪ G) _ _ (one_test ha) (one_test hb)
    (fun f g hfg => ⟨indicator_le (he f g hfg).1,indicator_le (he f g hfg).2⟩)
  have hm : (fun f => A.indicator (1 : Line → ℝ) f * B.indicator (1 : Line → ℝ) f) =
      (A ∩ B).indicator 1 := by
    funext f
    by_cases hf : f ∈ A <;> by_cases hg : f ∈ B <;> simp [hf,hg]
  rw [Opposite,hm,integral_indicator_one (ha.inter hb),integral_indicator_one ha,
    integral_indicator_one hb] at hi
  exact hi

theorem closed_sets (h : Brownian.Law σ V)
    (hA : ∀ y, IsClosed (A₀ y)) (hB : ∀ y, IsClosed (B₀ y)) (ho : Opposed x A₀ B₀)
    (S T : Set ℝ) :
    (σ : Measure Line).real ((⋂ y ∈ S, A₀ y) ∩ (⋂ y ∈ T, B₀ y)) ≤
      (σ : Measure Line).real (⋂ y ∈ S, A₀ y)*(σ : Measure Line).real (⋂ y ∈ T, B₀ y) := by
  let μ := (σ : Measure Line)
  have ht (a b : ℝ) : Tendsto (fun e : ℝ => (a+e)*(b+e)) (𝓝[>] 0) (𝓝 (a*b)) := by
    have hi : Tendsto (fun e : ℝ => (a+e)*(b+e)) (𝓝[>] 0) (𝓝 ((a+0)*(b+0))) :=
      (show Continuous (fun e : ℝ => (a+e)*(b+e)) by fun_prop).continuousWithinAt
    simpa using hi
  apply ge_of_tendsto (ht _ _)
  filter_upwards [self_mem_nhdsWithin] with e he
  obtain ⟨F,hF,h₁⟩ := approximate μ hA S (show 0 < e from he)
  obtain ⟨G,hG,h₂⟩ := approximate μ hB T (show 0 < e from he)
  refine (measureReal_mono (inter_subset_inter (biInter_subset_biInter_left hF)
    (biInter_subset_biInter_left hG)) (measure_ne_top _ _)).trans ?_
  exact (finite_sets h hA hB ho F G).trans
    (mul_le_mul h₁ h₂ measureReal_nonneg (measureReal_nonneg.trans h₁))

end Association

end
end KPZ.Jump
