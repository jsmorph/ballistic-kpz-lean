module

public import KPZ.ReferenceCompact.Whole
public import KPZ.Geodesics.Laws.Mapping

@[expose] public section

namespace KPZ.ReferenceCompact

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability Reference ReferenceSpatial ReferenceShape Set Comparison.Endpoint
open Response (walk)

variable {i j k l : ℤ} {n m r s t : ℕ} {a b c d p q u v x y A B C D K M R : ℝ}
  {z z' : Environment}
variable {α β : Rate} {w : State}
variable {X : ℝ}
variable {a₀ a₁ b₀ b₁ i₀ i₁ j₀ j₁ : ℤ}
open Interpolation
variable {v₀ v₁ : Vertex}
open KPZDirectedLandscape
open scoped Intrinsic
open Intrinsic (Passage)
open KPZDirectedLandscape.FieldProbability
variable {Q : FieldLaw} {L : Set R4up} {δ ε : ℝ} {κ : ℕ → ℕ} {F : Passage}
variable {ι : Type*} {ℓ : Filter ι} {N : ι → ℕ} {Z : ι → Environment}
  {qx : R4up} {V : ι → Vertex} {t₀ t₁ t₂ : ℝ}
variable {γ : ProbabilityMeasure Draw}

def observed (n : ℕ) (v : Fin m → Vertex) (z : Environment) : Fin m → ℝ :=
  fun i => whole n (v i) z

@[fun_prop] theorem measurable_observed (n : ℕ) (v : Fin m → Vertex) : Measurable (observed n v) :=
  Measurable.of_eval fun _ => (continuous_whole _ _).measurable

def distribution (n : ℕ) (v : Fin m → Vertex) : ProbabilityMeasure (Fin m → ℝ) :=
  ⟨field.map (observed n v),
    (Measure.isProbabilityMeasure_map_iff (measurable_observed n v).aemeasurable).mpr inferInstance⟩

theorem Joint.distribution_limit (h : Joint κ Q γ)
    {v : ℕ → Fin m → Vertex} {q : Fin m → R4up}
    (hv : ∀ i, Tendsto (fun n : ℕ => grid n (v n i)) atTop (𝓝 (q i).val)) :
    Tendsto (fun j => distribution (κ j) (v (κ j))) atTop (𝓝 (fieldMarginal q Q)) := by
  let eval (F : Passage) := fun i => F (q i)
  let X (j : ℕ) (w : Draw) := observed (κ j) (v (κ j)) (w.1 (κ j))
  let Y (w : Draw) := eval w.2
  have hm (j : ℕ) : Measurable (X j) :=
    (measurable_observed _ _).comp (h.lattice _).measurable
  have hn : Measurable Y := (measurable_fieldMarginal_eval q).comp measurable_snd
  have ha : ∀ᵐ w ∂(γ : Measure Draw), Tendsto (fun j => X j w) atTop (𝓝 (Y w)) := by
    simp only [tendsto_pi_nhds,ae_all_iff]
    exact fun i => h.whole_limit (v := fun n => v n i) (hv i)
  have ht := (tendstoInDistribution_of_ae_tendsto
    (fun j => (hm j).aemeasurable) hn.aemeasurable ha).tendsto
  have hy : (γ : Measure Draw).map Y = (fieldMarginal q Q : Measure (Fin m → ℝ)) := by
    rw [toMeasure_fieldMarginal,← h.landscape.map_eq,
      Measure.map_map (measurable_fieldMarginal_eval _) measurable_snd]
    rfl
  have hx (j : ℕ) : (γ : Measure Draw).map (X j) =
      (distribution (κ j) (v (κ j)) : Measure (Fin m → ℝ)) := by
    change _ = field.map (observed _ _)
    rw [← (h.lattice (κ j)).map_eq,Measure.map_map (measurable_observed _ _) (h.lattice _).measurable]
    rfl
  have he : γ.map Y = fieldMarginal q Q :=
    ProbabilityMeasure.toMeasure_injective hy
  rw [← he]
  apply ht.congr'
  exact Eventually.of_forall fun j => ProbabilityMeasure.toMeasure_injective (hx j)

theorem Joint.invariant (h : Joint κ Q γ) (ψ : C(R4up,R4up))
    (g : ℕ → Environment → Environment) (hg : ∀ n, MeasurePreserving (g n) field field)
    (T : ℕ → Vertex → Vertex)
    (ht : ∀ q : R4up, Tendsto (fun n : ℕ => grid n (T n (rounded n q))) atTop (𝓝 (ψ q).val))
    (he : ∀ n : ℕ, ∀ v : Vertex, ∀ K : ℝ, Within K n v → ∀ z : Environment,
      whole n (T n v) z = whole n v (g n z)) :
    MeasurePreserving (fun F : Passage => F.comp ψ) (Q : Measure Passage) Q := by
  apply Geodesics.Laws.law_ext
  intro m q
  let v (n : ℕ) := rounded n ∘ q
  let w (n : ℕ) := T n ∘ v n
  have ha := h.distribution_limit (v := w) (q := ψ ∘ q) (fun i => ht _)
  have hb := h.distribution_limit (v := v) (q := q) (fun i => rounded_limit _)
  apply tendsto_nhds_unique (f := fun j => distribution (κ j) (w (κ j))) ha
  apply hb.congr'
  have hv := eventually_all.mpr (fun i : Fin m => valid_eventually (q i))
  filter_upwards [h.diverges.eventually hv] with j hj
  have hr : observed (κ j) (v (κ j)) ∘ g (κ j) = observed (κ j) (w (κ j)) := by
    funext z i
    obtain ⟨K,hK⟩ := hj i
    exact (he _ _ K hK z).symm
  apply ProbabilityMeasure.toMeasure_injective
  change field.map (observed (κ j) (v (κ j))) = field.map (observed (κ j) (w (κ j)))
  conv_lhs => rw [← (hg (κ j)).map_eq]
  rw [Measure.map_map (measurable_observed _ _) (hg _).measurable,hr]

end
end KPZ.ReferenceCompact
