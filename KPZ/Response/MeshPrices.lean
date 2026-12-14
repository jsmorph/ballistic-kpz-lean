module

public import KPZ.Response.SquareBlock

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

@[fun_prop] theorem measurable_smoothPrice (τ : ℝ) (I : Finset ℤ) (z : ℤ → ℤ)
    (f : ℤ → ℝ) : Measurable (smoothPrice τ I z f) :=
  measurable_softMax (F := fun i x => walk (z i) x + f i) (fun _ => by fun_prop) _ _

namespace PriceList

variable {P : Measure Heights} [IsProbabilityMeasure P] {V : ℝ≥0} {L : PriceList}
  {C B ε τ u : ℝ} {a : ℤ} {R m ℓ N D : ℕ}

private theorem start_value (hP : WalkBounds P C) (V : ℝ≥0) (hτ : 0 < τ)
    (h : ∀ i ∈ L.I, a ≤ L.site i) :
    L.value P V τ a = ∫ y, smoothPrice τ L.I L.site L.price y ∂walkLaw V := by
  have he (p : Heights × Heights) : L.hybrid τ a p =
      smoothPrice τ L.I L.site L.price p.2 + (walk a p.1 - walk a p.2) := by
    unfold hybrid smoothPrice
    rw [← softMax_add hτ L.nonempty]
    apply softMax_congr
    intro i hi
    rw [min_eq_right (h i hi),max_eq_left (h i hi)]
    ring
  have hi : Integrable (smoothPrice τ L.I L.site L.price) (walkLaw V) :=
    integrable_softMax (F := walk ∘ L.site) (fun _ => measurable_walk _) (fun _ =>
      walk_integrable V _) hτ L.nonempty _
  have hf : MeasurePreserving Prod.fst (P.prod (walkLaw V)) P := measurePreserving_fst
  have hg : MeasurePreserving Prod.snd (P.prod (walkLaw V)) (walkLaw V) := measurePreserving_snd
  have h₁ : Integrable (fun p : Heights × Heights => walk a p.1) (P.prod (walkLaw V)) :=
    (hP.integrable a).comp_fst _
  have h₂ : Integrable (fun p : Heights × Heights => walk a p.2) (P.prod (walkLaw V)) :=
    (walk_integrable V a).comp_snd _
  have h₃ := integral_sub' h₁ h₂
  rw [integral_preserving hf (measurable_walk _),integral_preserving hg (measurable_walk _),
    hP.centered,walk_mean,sub_zero] at h₃
  unfold value
  simp_rw [he]
  have h₄ := integral_add (hi.comp_snd P) (h₁.sub h₂)
  rw [h₃,add_zero] at h₄
  exact h₄.trans (integral_preserving hg (measurable_smoothPrice _ _ _ _))

private theorem end_value (P : Measure Heights) [IsProbabilityMeasure P] (V : ℝ≥0) (τ : ℝ)
    (h : ∀ i ∈ L.I, L.site i ≤ a) :
    L.value P V τ a = ∫ x, smoothPrice τ L.I L.site L.price x ∂P := by
  have he (p : Heights × Heights) : L.hybrid τ a p =
      smoothPrice τ L.I L.site L.price p.1 := by
    apply softMax_congr
    intro i hi
    simp only [min_eq_left (h i hi),max_eq_right (h i hi),sub_self,add_zero]
  unfold value
  simp_rw [he]
  exact integral_preserving measurePreserving_fst (measurable_smoothPrice _ _ _ _)

def OnGrid (L : PriceList) (a : ℤ) (D N : ℕ) : Prop :=
  ∀ i ∈ L.I, ∃ j : ℕ, j ≤ N ∧ L.site i = gridPoint a D j

theorem OnGrid.gap (h : L.OnGrid a D N) (j : ℕ) :
    L.Gap (gridPoint a D j) (gridPoint a D j + D) := by
  intro i hi
  obtain ⟨k,_,he⟩ := h i hi
  rw [he,← gridPoint_succ]
  exact (le_or_gt k j).imp (fun h' => gridPoint_mono _ _ h')
    (fun h' => gridPoint_mono _ _ (Nat.succ_le_of_lt h'))

theorem OnGrid.compare (h : L.OnGrid a (m*ℓ) N) (hP : WalkBounds P C)
    (hQ : WalkBounds (walkLaw V) C) (hm : MixedAt P R ε)
    (hb : ∀ j : ℤ, NormBound P (blockSquares V ℓ m j) 2 (m*ℓ*B))
    (hτ : 0 < τ) (hu : 0 < u) (hℓ : 0 < ℓ)
    (h₁ : a ∈ window 0 R) (h₂ : gridPoint a (m*ℓ) N ∈ window 0 R) :
    |(∫ x, smoothPrice τ L.I L.site L.price x ∂P) -
      ∫ y, smoothPrice τ L.I L.site L.price y ∂walkLaw V| ≤
      N * (m * (stepError V C ε τ u ℓ (m*ℓ) + ℓ*B/(2*τ))) := by
  let z := gridPoint a (m*ℓ)
  let f := fun j => L.value P V τ (z j)
  have hz {j : ℕ} (hj : j ≤ N) : z j ∈ window 0 R := gridPoint_mem h₁ h₂ hj
  have hw : L.InWindow R := by
    intro i hi
    obtain ⟨k,hk,he⟩ := h i hi
    rw [he]
    exact hz hk
  have hs (j : ℕ) (hj : j ∈ Finset.range N) :
      |f (j+1) - f j| ≤ m * (stepError V C ε τ u ℓ (m*ℓ) + ℓ*B/(2*τ)) := by
    have hj' := Finset.mem_range.mp hj
    have he : z (j+1) = z j + (m*ℓ:ℕ) := gridPoint_succ _ _ _
    unfold f
    rw [he]
    exact (h.gap j).block hw hP hQ hm (hb _) hτ hu hℓ (hz hj'.le) (he ▸ hz hj')
  have ht := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hs)
  rw [Finset.sum_range_sub,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at ht
  have h₃ (i : ℤ) (hi : i ∈ L.I) : z 0 ≤ L.site i := by
    obtain ⟨k,_,he⟩ := h i hi
    exact (gridPoint_mono _ _ (Nat.zero_le k)).trans he.ge
  have h₄ (i : ℤ) (hi : i ∈ L.I) : L.site i ≤ z N := by
    obtain ⟨k,hk,he⟩ := h i hi
    exact he.le.trans (gridPoint_mono _ _ hk)
  rw [← start_value hP V hτ h₃,← end_value P V τ h₄]
  exact ht

end PriceList

end Response

end
end KPZ
