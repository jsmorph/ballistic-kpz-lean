module

public import KPZ.Response.Coefficients
public import KPZ.Response.SpatialData
public import KPZ.Response.IncrementBounds

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open ProbabilityTheory

variable {P : Measure Heights} [IsProbabilityMeasure P] {s t : ℤ} {L : PriceList} {ℓ : ℕ}

theorem increment_mean (V : ℝ≥0) (s t : ℤ) :
    (∫ y, increment s t y ∂walkLaw V) = 0 := by
  simp only [increment,Pi.sub_apply]
  rw [integral_sub (walk_integrable V _) (walk_integrable V _),walk_mean,walk_mean,sub_zero]

theorem increment_sq_mean (V : ℝ≥0) (hℓ : t = s+ℓ) :
    (∫ y, (increment s t y)^2 - (V : ℝ)*ℓ ∂walkLaw V) = 0 := by
  have hl : MeasurePreserving (increment s t) (walkLaw V) (gaussianReal 0 ((t-s).toNat * V)) :=
    walk_sub_law V (by omega : s ≤ t)
  have h₂ : MemLp (increment s t) 2 (walkLaw V) :=
    (normalNorm_bound hl (by norm_num : (2:ENNReal) ≠ ⊤)).finite
  have he := variance_eq_sub h₂
  rw [increment_mean,zero_pow (by decide : 2 ≠ 0),sub_zero,← variance_id_map hl.measurable.aemeasurable,
    hl.map_eq,variance_id_gaussianReal,show (t-s).toNat = ℓ by omega] at he
  simp only [NNReal.coe_mul,NNReal.coe_natCast,Pi.pow_apply] at he
  rw [integral_sub h₂.integrable_sq (integrable_const _),integral_const,probReal_univ,one_smul,
    ← he,mul_comm,sub_self]

private theorem increment_mask {E : Box} (hst : s ≤ t) (hE : Finset.Ioc s t ⊆ E) (x : Heights) :
    walk t (mask E x) - walk s (mask E x) = walk t x - walk s x := by
  rw [walk_sub hst,walk_sub hst]
  exact Finset.sum_congr rfl fun _ hi => ite_eq_left (hE hi)

theorem PriceList.Gap.independent (h : L.Gap s t) (hst : s ≤ t) (V : ℝ≥0) (τ : ℝ) :
    IndepFun (fun p : Heights × Heights => (L.left τ s p.1,L.right τ s t p.1 p.2))
      (increment s t ∘ Prod.snd) (P.prod (walkLaw V)) := by
  let E := L.I.biUnion fun i => Finset.Ioc t (L.site i)
  have he : Disjoint E (Finset.Ioc s t) := by
    apply Finset.disjoint_left.mpr
    intro j hj hj'
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hj
    exact (Finset.mem_Ioc.mp hi).1.not_ge (Finset.mem_Ioc.mp hj').2
  have hi := independent_products (indepFun_const_right (μ := P) id (0:ℝ))
    (mask_independent V he) measurable_id measurable_const (measurable_mask _) (measurable_mask _)
  have hf := ((L.measurable_left τ s).comp (measurable_fst (β := Heights))).prodMk
    (L.measurable_right τ s t)
  have hg : Measurable (fun p : ℝ × Heights => increment s t p.2) :=
    (measurable_increment s t).comp measurable_snd
  apply (hi.comp hf hg).congr
  · filter_upwards with p
    simp only [Function.comp_apply,Prod.map,id_eq,Prod.mk.injEq,true_and,right]
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨hi,he'⟩ := Finset.mem_filter.mp hi
    have hs : Finset.Ioc t (L.site i) ⊆ E :=
      fun j hj => Finset.mem_biUnion.mpr ⟨i,hi,hj⟩
    rw [increment_mask ((h i hi).resolve_left he') hs]
  · exact ae_of_all _ fun p => increment_mask hst (Finset.Subset.refl _) p.2

private theorem PriceList.Gap.zero_moment (h : L.Gap s t) (hst : s ≤ t) (V : ℝ≥0) (τ : ℝ)
    {f : ℝ × ℝ → ℝ} {g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hz : (∫ y, g (increment s t y) ∂walkLaw V) = 0) :
    (∫ p, f (L.left τ s p.1,L.right τ s t p.1 p.2) * g (increment s t p.2)
      ∂P.prod (walkLaw V)) = 0 := by
  let F := fun p : Heights × Heights => f (L.left τ s p.1,L.right τ s t p.1 p.2)
  let G := fun p : Heights × Heights => g (increment s t p.2)
  have hi : IndepFun F G (P.prod (walkLaw V)) := (h.independent hst V τ).comp hf hg
  have hF : Measurable F := hf.comp
    (((L.measurable_left _ _).comp measurable_fst).prodMk (L.measurable_right _ _ _))
  have hG : Measurable G := hg.comp ((measurable_increment _ _).comp measurable_snd)
  have h₀ : (∫ p, G p ∂P.prod (walkLaw V)) = 0 :=
    (integral_preserving (measurePreserving_snd (μ := P))
      (hg.comp (measurable_increment _ _))).trans hz
  change (∫ p, (F * G) p ∂P.prod (walkLaw V)) = 0
  rw [hi.integral_mul_eq_mul_integral hF.aestronglyMeasurable hG.aestronglyMeasurable,h₀,mul_zero]

theorem PriceList.Gap.noise_linear (h : L.Gap s t) (hst : s ≤ t) (V : ℝ≥0) (τ : ℝ) :
    (∫ p, L.linearCoef τ s t p * increment s t p.2 ∂P.prod (walkLaw V)) = 0 :=
  h.zero_moment hst V τ (f := fun q => weight τ q.1 q.2 0)
    (by unfold weight; fun_prop) measurable_id (increment_mean V s t)

theorem PriceList.Gap.noise_quadratic (h : L.Gap s t) (hℓ : t = s+ℓ) (V : ℝ≥0) (τ : ℝ) :
    (∫ p, L.quadraticCoef τ s t p * ((increment s t p.2)^2 - (V:ℝ)*ℓ)
      ∂P.prod (walkLaw V)) = 0 :=
  h.zero_moment (by omega) V τ (f := fun q => curvature τ q.1 q.2 0)
    (g := fun z => z^2 - (V:ℝ)*ℓ)
    (by unfold curvature weight; fun_prop) (by fun_prop) (increment_sq_mean V hℓ)

end Response

end
end KPZ
