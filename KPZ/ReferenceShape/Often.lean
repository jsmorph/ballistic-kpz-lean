module

public import KPZ.ReferenceShape.Scaled

@[expose] public section

namespace KPZ.ReferenceShape

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability
open Reference Set Comparison.Endpoint
open Response (walk)

variable {m : ℕ} {i j k : ℤ} {x y z r s d t u v : ℝ} {a b c : Rate}
open ReferenceSpatial ReferenceCompact

variable {l : ℤ} {D R : ℝ} {w : State}
open Profiles KPZDirectedLandscape Intrinsic Drift Geodesics

variable {τ : Time} {Q : FieldLaw} {γ : ProbabilityMeasure Realization} {n : ℕ}

theorem often {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : ℕ → Ω → Prop} {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ᶠ n in atTop, Except μ δ (P n)) :
    Except μ δ (fun x => ∃ᶠ n in atTop, P n x) := by
  let E (m : ℕ) := {x | ∀ n ≥ m, ¬P n x}
  have hm : Monotone E := fun _ _ hab _ hx n hn => hx n (hab.trans hn)
  have hu : μ (⋃ m, E m) ≤ ENNReal.ofReal δ := by
    apply le_of_tendsto (tendsto_measure_iUnion_atTop hm)
    filter_upwards [h] with n hn
    apply le_trans _ (ENNReal.ofReal_le_ofReal hn)
    rw [ofReal_measureReal]
    exact measure_mono fun x hx => hx n le_rfl
  have he : {x | ¬∃ᶠ n in atTop, P n x} = ⋃ m, E m := by
    ext x
    simp only [mem_ofPred_eq,not_frequently,eventually_atTop,mem_iUnion,E]
  rw [Comparison.Endpoint.Except,he,measureReal_def]
  exact (ENNReal.toReal_le_of_le_ofReal hδ hu)

def RowBound (τ : Time) (x y u R : ℝ) (F : Passage) : Prop :=
  ∀ t ∈ Icc y (y+canonicalWidth τ),
    |fieldAt F 0 τ.val τ.property x t + (y-x)^2/τ.val| ≤ slack u R*canonicalHeight τ

theorem closed_row : IsClosed {F | RowBound τ x y u R F} := by
  unfold RowBound
  simp only [ofPred_forall]
  refine isClosed_iInter fun t => isClosed_iInter fun _ =>
    isClosed_le ?_ continuous_const
  unfold fieldAt
  fun_prop

theorem extend_rational {F : Passage} (h : ∀ t : ℚ, (t:ℝ) ∈ Icc y (y+canonicalWidth τ) →
    |fieldAt F 0 τ.val τ.property 0 t + y^2/τ.val| ≤ slack u R*canonicalHeight τ) :
    RowBound τ 0 y u R F := by
  let g (t : ℝ) := |fieldAt F 0 τ.val τ.property 0 t + y^2/τ.val|
  have hg : Continuous g := by unfold g fieldAt; fun_prop
  have ha : Ioo y (y+canonicalWidth τ) ⊆ {t | g t ≤ slack u R*canonicalHeight τ} := by
    intro t ht
    by_contra hn
    have hn' : slack u R*canonicalHeight τ < g t := not_le.mp hn
    have ho : IsOpen (Ioo y (y+canonicalWidth τ) ∩ {t | slack u R*canonicalHeight τ < g t}) :=
      isOpen_Ioo.inter (isOpen_lt continuous_const hg)
    obtain ⟨q,hq,hg'⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open ho ⟨t,ht,hn'⟩
    exact (not_lt.mpr (h q (Ioo_subset_Icc_self hq))) hg'
  have hu := closure_minimal ha (isClosed_le hg continuous_const)
  rw [closure_Ioo (lt_add_of_pos_right y (canonicalWidth_pos τ)).ne] at hu
  simpa only [RowBound,sub_zero] using (show ∀ t ∈ Icc y (y+canonicalWidth τ),
    g t ≤ slack u R*canonicalHeight τ from fun _ ht => hu ht)

end
end KPZ.ReferenceShape
