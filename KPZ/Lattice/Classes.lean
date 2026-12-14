module

public import KPZ.Lattice.Layers
public import Mathlib.Probability.Independence.Basic

@[expose] public section

namespace KPZ.Lattice

open MeasureTheory ProbabilityTheory Penalty Real Set
open scoped Classical
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {Z : Point → Ω → ℝ} {S T : Finset Point} {z : Point} {L : ℕ} {p : ℝ → ℝ}

def IndependentOn (μ : Measure Ω) (Z : Point → Ω → ℝ) (S : Finset Point) :=
  iIndepFun (fun i : S => Z i) μ

theorem IndependentOn.subset (h : IndependentOn μ Z S) (ht : T ⊆ S) :
    IndependentOn μ Z T := by
  let g : ↥T → ↥S := fun i => ⟨i,ht i.prop⟩
  exact iIndepFun.precomp (g := g) (fun _ _ he => Subtype.ext (congrArg (fun x : ↥S => x.val) he)) h

theorem IndependentOn.joint (h : IndependentOn μ Z S) {u q : ℝ}
    (hp : ∀ y ∈ S, μ.real (above Z u y) ≤ q) (T : Finset Point) (ht : T ⊆ S) :
    μ.real (⋂ y ∈ T, above Z u y) ≤ q^T.card := by
  have hj := iIndepFun_iff_measure_inter_preimage_eq_mul.mp (h.subset ht) T.attach
    (sets := fun _ => Ioi u) (fun _ _ => measurableSet_Ioi)
  have he : (⋂ y ∈ T, above Z u y) = ⋂ i ∈ T.attach, (Z i.val) ⁻¹' Ioi u := by
    ext ω
    simp [above]
  rw [Measure.real,he,hj,ENNReal.toReal_prod,← Finset.card_attach (s := T),← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg)
    fun y _ => hp _ (ht y.prop)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {c : Point → ι}

theorem split_classes (c : Point → ι) (S z L f) :
    maximum S z L f ≤ ∑ i, maximum (S.filter (fun y => c y = i)) z L f := by
  apply maximum_le
  intro T ht h
  rw [← Finset.sum_fiberwise T c f]
  exact Finset.sum_le_sum fun i _ => (h.subset (Finset.filter_subset (fun y => c y = i) T)).le_maximum
    (Finset.filter_subset_filter _ ht) f

variable [IsProbabilityMeasure μ]

theorem sparse_classes (hZ : ∀ y ∈ S, Measurable (Z y)) (hp : ∀ u > 0, 0 ≤ p u)
    (hi : IntegrableOn (fun u => √(p u)) (Ioi 0))
    (hc : ∀ i, IndependentOn μ Z (S.filter (fun y => c y = i)))
    (ht : ∀ u > 0, ∀ y ∈ S, μ.real (above Z u y) ≤ p u) (z L) :
    Integrable (fun ω => maximum S z L (fun y => Z y ω)) μ ∧
      (∫ ω, maximum S z L (fun y => Z y ω) ∂μ) ≤
        Fintype.card ι * (12*(L+1)*∫ u in Ioi (0:ℝ), √(p u)) := by
  let A (i : ι) := S.filter fun y => c y = i
  let F (i : ι) (ω : Ω) := maximum (A i) z L (fun y => Z y ω)
  have h (i : ι) : Integrable (F i) μ ∧
      (∫ ω, F i ω ∂μ) ≤ 12*(L+1)*∫ u in Ioi (0:ℝ), √(p u) :=
    sparse_maximum (fun y hy => hZ y (Finset.mem_filter.mp hy).1) hp
      (fun u hu => (hc i).joint fun y hy => ht u hu y (Finset.mem_filter.mp hy).1) hi z L
  have hb := integrable_finsetSum Finset.univ (fun i _ => (h i).1)
  have ha (ω : Ω) : maximum S z L (fun y => Z y ω) ≤ ∑ i, F i ω := split_classes c S z L _
  have hI := hb.mono_nonneg (measurable_maximum hZ z L).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => maximum_nonneg _ _ _ _) (Filter.Eventually.of_forall ha)
  refine ⟨hI,(integral_mono hI hb ha).trans ?_⟩
  rw [integral_finsetSum _ (fun i _ => (h i).1)]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).2)

end
end KPZ.Lattice
