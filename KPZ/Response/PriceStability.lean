module

public import KPZ.Response.Offers

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

variable {Ω Ω' Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Λ]
  {μ : Measure Ω} {ν : Measure Ω'} {κ : Measure Λ}
  {F F' : ℤ → Ω → ℝ} {G : ℤ → Ω' → ℝ} {H : ℤ → Λ → ℝ}
  {R r : ℕ} {ε δ : ℝ}

theorem PriceComparison.symm (h : PriceComparison μ F ν G R ε) :
    PriceComparison ν G μ F R ε :=
  ⟨h.right,h.left,fun I hi hI p => (abs_sub_comm _ _).le.trans (h.close I hi hI p)⟩

theorem PriceComparison.trans (h : PriceComparison μ F ν G R ε)
    (h' : PriceComparison ν G κ H R δ) : PriceComparison μ F κ H R (ε+δ) :=
  ⟨h.left,h'.right,fun I hi hI p => (abs_sub_le _ _ _).trans
    (add_le_add (h.close I hi hI p) (h'.close I hi hI p))⟩

theorem PriceComparison.mono (h : PriceComparison μ F ν G R ε) (hr : r ≤ R) (he : ε ≤ δ) :
    PriceComparison μ F ν G r δ := by
  refine ⟨h.left,h.right,?_⟩
  intro I hi hI p
  refine (h.close I ?_ hI p).trans he
  exact fun i hii => mem_window.mpr ((mem_window.mp (hi hii)).trans hr)

theorem pricedMax_measurable (hF : ∀ i, Measurable (F i))
    {I : Finset ℤ} (hI : I.Nonempty) (p : ℤ → ℝ) : Measurable (pricedMax F I hI p) := by
  have he : pricedMax F I hI p = I.sup' hI (fun i ω => F i ω + p i) := by
    funext ω
    rw [Finset.sup'_apply]
    rfl
  rw [he]
  exact Finset.measurable_sup' hI (fun i _ => (hF i).add measurable_const)

omit [MeasurableSpace Ω] in
theorem pricedMax_stability {I : Finset ℤ} (hI : I.Nonempty) (p : ℤ → ℝ)
    (F F' : ℤ → Ω → ℝ) (ω : Ω) :
    |pricedMax F I hI p ω - pricedMax F' I hI p ω| ≤ ∑ i ∈ I, |F i ω - F' i ω| := by
  have aux (X Y : ℤ → Ω → ℝ) :
      pricedMax X I hI p ω - pricedMax Y I hI p ω ≤ ∑ i ∈ I, |X i ω - Y i ω| := by
    rw [sub_le_iff_le_add]
    apply pricedMax_le
    intro i hi
    have hb := Finset.single_le_sum (s := I) (f := fun j => |X j ω - Y j ω|)
      (fun _ _ => abs_nonneg _) hi
    linarith [le_pricedMax Y hi p ω,le_abs_self (X i ω - Y i ω)]
  apply abs_sub_le_iff.mpr
  refine ⟨aux F F',?_⟩
  simpa only [abs_sub_comm (F' _ ω)] using aux F' F

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem priceComparison_of_error (hF : ∀ i, Integrable (F i) μ)
    (hF' : ∀ i, Integrable (F' i) μ)
    (he : ∀ i ∈ window 0 R, (∫ ω, |F i ω - F' i ω| ∂μ) ≤ δ) :
    PriceComparison μ F μ F' R ((window 0 R).card * δ) := by
  refine ⟨hF,hF',?_⟩
  intro I hi hI p
  have he' (i) (_ : i ∈ window 0 R) : Integrable (fun ω => |F i ω - F' i ω|) μ :=
    ((hF i).sub (hF' i)).abs
  rw [← integral_sub (pricedMax_integrable hF hI p) (pricedMax_integrable hF' hI p),
    ← Real.norm_eq_abs]
  apply le_trans (norm_integral_le_of_norm_le (integrable_finsetSum _ he') ?_)
  · rw [integral_finsetSum _ he']
    simpa using Finset.sum_le_card_nsmul _ _ _ he
  · refine Eventually.of_forall fun ω => ?_
    rw [Real.norm_eq_abs]
    exact (pricedMax_stability hI p F F' ω).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => abs_nonneg _))

def anchor (F : ℤ → Ω → ℝ) (i : ℤ) (ω : Ω) := F i ω - F 0 ω

omit [MeasurableSpace Ω] in
@[simp] theorem anchor_zero (F : ℤ → Ω → ℝ) (ω : Ω) : anchor F 0 ω = 0 := sub_self _

omit [MeasurableSpace Ω] in
theorem pricedMax_anchor (F : ℤ → Ω → ℝ) {I : Finset ℤ} (hI : I.Nonempty)
    (p : ℤ → ℝ) (ω : Ω) :
    pricedMax (anchor F) I hI p ω = pricedMax F I hI p ω - F 0 ω := by
  simp only [pricedMax,anchor,sub_eq_add_neg,Finset.sup'_add,add_right_comm _ (-(F 0 ω))]

theorem PriceComparison.anchor (h : PriceComparison μ F ν G R ε) :
    PriceComparison μ (anchor F) ν (anchor G) R (2*ε) := by
  refine ⟨fun i => (h.left i).sub (h.left 0),fun i => (h.right i).sub (h.right 0),?_⟩
  intro I hi hI p
  have hzero := h.close {0} (by simp) (Finset.singleton_nonempty _) (fun _ => 0)
  simp only [pricedMax,Finset.sup'_singleton,add_zero] at hzero
  simp only [pricedMax_anchor]
  rw [integral_sub (pricedMax_integrable h.left hI p) (h.left 0),
    integral_sub (pricedMax_integrable h.right hI p) (h.right 0),two_mul]
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add (h.close I hi hI p) hzero)

omit [IsProbabilityMeasure ν] in
theorem PriceComparison.comp_left (h : PriceComparison μ F ν G R ε)
    {φ : Λ → Ω} (hφ : MeasurePreserving φ κ μ) :
    PriceComparison κ (fun i => F i ∘ φ) ν G R ε := by
  refine ⟨fun i => hφ.integrable_comp_of_integrable (h.left i),h.right,?_⟩
  intro I hi hI p
  have hf := (pricedMax_integrable h.left hI p).aestronglyMeasurable
  rw [← hφ.map_eq] at hf
  change |(∫ l, pricedMax F I hI p (φ l) ∂κ) - _| ≤ ε
  rw [← integral_map hφ.measurable.aemeasurable hf,hφ.map_eq]
  exact h.close I hi hI p

end Response

end
end KPZ
