module

public import KPZ.Triangle.Volume

@[expose] public section

namespace KPZ.Triangle

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

variable {ι α β γ : Type*}

def reindex (e : α ⊕ β ⊕ γ ≃ ι) :
    (ι → ℝ) ≃ᵐ (α → ℝ) × (β → ℝ) × (γ → ℝ) :=
  ((MeasurableEquiv.piCongrLeft (fun _ => ℝ) e).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ))).trans
    ((MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ)))

theorem reindex_apply (e : α ⊕ β ⊕ γ ≃ ι) (x : ι → ℝ) :
    reindex e x =
      ((fun i => x (e (.inl i))), (fun j => x (e (.inr (.inl j)))),
        (fun k => x (e (.inr (.inr k))))) := by
  let q := MeasurableEquiv.piCongrLeft (fun _ => ℝ) e
  have he : q.symm x = fun i => x (e i) := by
    funext i
    exact (MeasurableEquiv.piCongrLeft_apply_apply e (β := fun _ => ℝ) (q.symm x) i).symm.trans
      (congrFun (q.apply_symm_apply x) (e i))
  change (MeasurableEquiv.prodCongr _ _) ((MeasurableEquiv.sumPiEquivProdPi _) (q.symm x)) = _
  rw [he]
  rfl

variable [Fintype ι] [Fintype α] [Fintype β] [Fintype γ]

theorem reindex_preserving (e : α ⊕ β ⊕ γ ≃ ι) :
    MeasurePreserving (reindex e) volume volume := by
  have he : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e) volume volume :=
    measurePreserving_piCongrLeft (fun _ => volume) e
  have h₁ : MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi
      (fun _ : α ⊕ β ⊕ γ => ℝ)) volume volume :=
    measurePreserving_sumPiEquivProdPi (fun _ => volume)
  have h₂ : MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi
      (fun _ : β ⊕ γ => ℝ)) volume volume :=
    measurePreserving_sumPiEquivProdPi (fun _ => volume)
  exact ((MeasurePreserving.id volume).prod h₂).comp (h₁.comp (he.symm _))

theorem split_integral (e : α ⊕ β ⊕ γ ≃ ι) {f : (ι → ℝ) → ℝ}
    {g : (α → ℝ) → (β → ℝ) → (γ → ℝ) → ℝ}
    (hf : Integrable f)
    (he : ∀ x, f x = g (fun i => x (e (.inl i))) (fun j => x (e (.inr (.inl j))))
      (fun k => x (e (.inr (.inr k))))) :
    (∫ x, f x) = ∫ a, ∫ b, ∫ c, g a b c := by
  let G (w : (α → ℝ) × (β → ℝ) × (γ → ℝ)) := g w.1 w.2.1 w.2.2
  have h : f = G ∘ reindex e := by
    funext x
    rw [Function.comp_apply,reindex_apply]
    exact he x
  have hp := reindex_preserving e
  have hg : Integrable G := (hp.integrable_comp_emb (reindex e).measurableEmbedding).mp (h ▸ hf)
  rw [h,Function.comp_def,hp.integral_comp']
  refine (integral_prod _ hg).trans ?_
  apply integral_congr_ae
  filter_upwards [hg.prod_right_ae] with a ha
  exact integral_prod _ ha

end
end KPZ.Triangle
