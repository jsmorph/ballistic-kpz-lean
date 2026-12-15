module

public import KPZ.Response.CountableOrder
public import KPZ.Response.UnitCoordinates

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

namespace Transport

variable {μ : Measure ℕ} [IsProbabilityMeasure μ]

private theorem chebyshev {f g : ℕ → ℝ} (hf : Monotone f) (hg : Monotone g)
    (hfi : Integrable f μ) (hgi : Integrable g μ)
    (hi : Integrable (fun x => f x * g x) μ) :
    (∫ x, f x ∂μ) * (∫ x, g x ∂μ) ≤ ∫ x, f x * g x ∂μ := by
  have h (x : ℕ) : f x * (∫ y, g y ∂μ) + (∫ y, f y ∂μ) * g x ≤
      f x * g x + ∫ y, f y * g y ∂μ := by
    have hx (y : ℕ) : f x * g y + f y * g x ≤ f x * g x + f y * g y := by
      rcases le_total x y with he|he
      · linarith only [mul_nonneg (sub_nonneg.mpr (hf he)) (sub_nonneg.mpr (hg he))]
      · linarith only [mul_nonneg (sub_nonneg.mpr (hf he)) (sub_nonneg.mpr (hg he))]
    have hk := integral_mono ((hgi.const_mul (f x)).add (hfi.mul_const (g x)))
      ((integrable_const (f x * g x)).add hi) hx
    simp only [Pi.add_apply] at hk
    rw [integral_add (hgi.const_mul _) (hfi.mul_const _),integral_const_mul,integral_mul_const,
      integral_add (integrable_const _) hi,integral_const,probReal_univ,one_smul] at hk
    exact hk
  have hk := integral_mono ((hfi.mul_const _).add (hgi.const_mul _))
    (hi.add (integrable_const _)) h
  simp only [Pi.add_apply] at hk
  rw [integral_add (hfi.mul_const _) (hgi.const_mul _),integral_mul_const,integral_const_mul,
    integral_add hi (integrable_const _),integral_const,probReal_univ,one_smul] at hk
  linarith only [hk]

private theorem harris_fin (μ : Measure ℕ) [IsProbabilityMeasure μ] (n : ℕ)
    {U V : Set (Fin n → ℕ)} (hu : IsUpperSet U) (hv : IsUpperSet V) :
    (Measure.pi (fun _ => μ)).real U * (Measure.pi (fun _ => μ)).real V ≤
      (Measure.pi (fun _ => μ)).real (U ∩ V) := by
  induction n with
  | zero =>
    have h (U : Set (Fin 0 → ℕ)) : U = ∅ ∨ U = Set.univ := by
      rcases U.eq_empty_or_nonempty with h | ⟨x,hx⟩
      · exact Or.inl h
      exact Or.inr (Set.eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx)
    rcases h U with rfl|rfl <;> simp
  | succ n ih =>
    let ν := Measure.pi (fun _ : Fin n => μ)
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℕ) 0).symm
    have he : Monotone e := (Fin.insertNthOrderIso (fun _ : Fin (n+1) => ℕ) 0).monotone
    have hp : MeasurePreserving e (μ.prod ν) (Measure.pi (fun _ => μ)) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm _
    let event := fun (A : Set (Fin (n+1) → ℕ)) (x : ℕ) => {y | e (x,y) ∈ A}
    let p := fun (A : Set (Fin (n+1) → ℕ)) (x : ℕ) => ν.real (event A x)
    have heq (A : Set (Fin (n+1) → ℕ)) : (Measure.pi (fun _ => μ)).real A = ∫ x, p A x ∂μ := by
      have ha := (Set.to_countable A).measurableSet
      have hi : Integrable ((e ⁻¹' A).indicator (1 : ℕ × (Fin n → ℕ) → ℝ)) (μ.prod ν) :=
        (integrable_const (1:ℝ) (μ := μ.prod ν)).indicator (hp.measurable ha)
      rw [← hp.measureReal_preimage ha.nullMeasurableSet,← integral_indicator_one
        (hp.measurable ha),integral_prod _ hi]
      exact integral_congr_ae (ae_of_all _ fun x => integral_indicator_one
        (Set.to_countable (event A x)).measurableSet)
    have hmono {A : Set (Fin (n+1) → ℕ)} (ha : IsUpperSet A) : Monotone (p A) := by
      intro x x' hxx
      exact measureReal_mono (fun y hy => ha (he (show (x,y) ≤ (x',y) from ⟨hxx,le_rfl⟩)) hy)
    have hinc {A : Set (Fin (n+1) → ℕ)} (ha : IsUpperSet A) (x : ℕ) : IsUpperSet (event A x) :=
      fun y z hyy hy => ha (he (show (x,y) ≤ (x,z) from ⟨le_rfl,hyy⟩)) hy
    have hbound (A : Set (Fin (n+1) → ℕ)) (x : ℕ) : ‖p A x‖ ≤ 1 := by
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ p A x from measureReal_nonneg)]
      exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    have hi (A : Set (Fin (n+1) → ℕ)) : Integrable (p A) μ :=
      Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1 (ae_of_all _ (hbound A))
    have hm : Integrable (fun x => p U x * p V x) μ :=
      Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1 (ae_of_all _ fun x => by
        rw [norm_mul]
        exact (mul_le_mul (hbound _ _) (hbound _ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    rw [heq,heq,heq]
    exact (chebyshev (hmono hu) (hmono hv) (hi _) (hi _) hm).trans
      (integral_mono hm (hi _) fun x => ih (hinc hu x) (hinc hv x))

/-- Positive association of increasing events for independent natural-valued variables. -/
theorem harris_pi (μ : Measure ℕ) [IsProbabilityMeasure μ] {J : Type} [Fintype J]
    {U V : Set (J → ℕ)} (hu : IsUpperSet U) (hv : IsUpperSet V) :
    (Measure.pi (fun _ => μ)).real U * (Measure.pi (fun _ => μ)).real V ≤
      (Measure.pi (fun _ => μ)).real (U ∩ V) := by
  let e := (Fintype.equivFin J).symm
  let f := MeasurableEquiv.piCongrLeft (fun _ : J => ℕ) e
  have hm : Monotone f := by
    intro x y h i
    obtain ⟨j,rfl⟩ := e.surjective i
    unfold f
    rw [MeasurableEquiv.piCongrLeft_apply_apply,MeasurableEquiv.piCongrLeft_apply_apply]
    exact h j
  have hp := measurePreserving_piCongrLeft (fun _ : J => μ) e
  have h {U : Set (J → ℕ)} (hu : IsUpperSet U) : IsUpperSet (f ⁻¹' U) :=
    fun _ _ hxy hx => hu (hm hxy) hx
  have he (A : Set (J → ℕ)) : (Measure.pi (fun _ => μ)).real A =
      (Measure.pi (fun _ => μ)).real (f ⁻¹' A) :=
    (hp.measureReal_preimage (Set.to_countable A).measurableSet.nullMeasurableSet).symm
  rw [he U,he V,he (U ∩ V)]
  exact harris_fin μ _ (h hu) (h hv)

end Transport

end Response

end
end KPZ
