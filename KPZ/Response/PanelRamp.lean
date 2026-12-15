module

public import KPZ.Response.Ramp
public import KPZ.Response.Itinerary

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Harris ProbabilityTheory

namespace Ramp

open Exposure

variable {n : ℕ} {B : Box} {t : ℝ≥0}

abbrev law (B : Box) (t : ℝ≥0) (n : ℕ) : Measure (Sequence n) :=
  panelLaw B (fun _ => t)

theorem resampling (B : Box) (t : ℝ≥0) (i : Fin n) :
    MeasurePreserving (fun p : Sequence n × History => Function.update p.1 i p.2)
      ((law B t n).prod (historyLaw B t)) (law B t n) := by
  refine ⟨measurable_of_countable _,Measure.ext_of_lintegral _ fun f hf => ?_⟩
  rw [lintegral_map hf (measurable_of_countable _),
    lintegral_prod _ (measurable_of_countable _).aemeasurable]
  apply lintegral_eq_of_lmarginal_eq {i} (measurable_of_countable _) hf
  rw [lmarginal_singleton,lmarginal_singleton]
  simp only [Function.update_idem,lintegral_const,measure_univ,mul_one]

theorem swap_integral {U V : Sequence n → ℝ} (i : Fin n)
    (hu : Integrable U (law B t n)) (hv : Integrable V (law B t n))
    (h : ∀ r, (∫ s, U (Function.update r i s) ∂historyLaw B t) ≤
      ∫ s, V (Function.update r i s) ∂historyLaw B t) :
    (∫ r, U r ∂law B t n) ≤ ∫ r, V r ∂law B t n := by
  have he := resampling B t i
  have hU := he.integrable_comp_of_integrable hu
  have hV := he.integrable_comp_of_integrable hv
  simp only [Function.comp_def] at hU hV
  rw [← integral_preserving he (measurable_of_countable U),
    ← integral_preserving he (measurable_of_countable V),
    integral_prod _ hU,integral_prod _ hV]
  exact integral_mono hU.integral_prod_left hV.integral_prod_left h

def centered (B : Box) (t : ℝ≥0) (i : Fin n) (E : Set History) (r : Sequence n) :=
  hit E (r i) - (historyLaw B t).real E

theorem centered_bound (B : Box) (t : ℝ≥0) (i : Fin n) (E : Set History) (r : Sequence n) :
    |centered B t i E r| ≤ 1 := by
  apply abs_le.mpr
  have hh := hit_bounds E (r i)
  have hl := measureReal_nonneg (μ := historyLaw B t) (s := E)
  have hu := measureReal_le_one (μ := historyLaw B t) (s := E)
  unfold centered
  constructor <;> linarith only [hh.1,hh.2,hl,hu]

theorem hit_update (O : Set (Sequence n)) (r : Sequence n) (i : Fin n) (s : History) :
    hit O (Function.update r i s) = hit {s | Function.update r i s ∈ O} s := by
  simp [hit,Set.indicator]

structure Panel (B : Box) (t : ℝ≥0) (A : ℝ) (F L : Sequence n → ℝ) (i : Fin n)
    (E : Set History) (O : Set (Sequence n)) : Prop where
  success : E.Nonempty
  compare : ∀ r, Comparison A (fun s => F (Function.update r i s))
    (fun s => L (Function.update r i s)) E {s | Function.update r i s ∈ O}
  finite : ∀ r, Integrable (fun s => L (Function.update r i s)) (historyLaw B t)
  outside : ∀ r, IndepFun (hit E) (fun s => L (Function.update r i s)) (historyLaw B t)

variable {A : ℝ} {F L : Sequence n → ℝ} {i : Fin n}
  {E : Set History} {O : Set (Sequence n)}

theorem Panel.control (h : Panel B t A F L i E O) (r : Sequence n) :
    rise A (F r) (L r) ∈ Set.Icc 0 A := by
  have hl := (h.compare r).lower (r i)
  simp at hl
  exact rise_bounds (h.compare r).scale.le hl

theorem Panel.integrable (h : Panel B t A F L i E O) :
    Integrable (fun r => centered B t i E r * rise A (F r) (L r)) (law B t n) := by
  apply Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable A
  filter_upwards with r
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (h.control r).1]
  exact (mul_le_of_le_one_left (h.control r).1 (centered_bound _ _ _ _ _)).trans (h.control r).2

theorem Panel.covariance (h : Panel B t A F L i E O) :
    (historyLaw B t).real E * (A/2) * (law B t n).real O ≤
      ∫ r, centered B t i E r * rise A (F r) (L r) ∂law B t n := by
  have hi : Integrable (hit O) (law B t n) :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (ae_of_all _ fun r => by
        rw [Real.norm_of_nonneg (hit_bounds O r).1]
        exact (hit_bounds O r).2)
  rw [← hit_mean (Set.to_countable O).measurableSet,← integral_const_mul]
  apply swap_integral i (hi.const_mul _) h.integrable
  intro r
  simp_rw [hit_update O r i,centered,Function.update_self]
  rw [integral_const_mul,hit_mean MeasurableSet.of_discrete]
  exact (h.compare r).covariance (h.finite r) h.success (h.outside r)

end Ramp

end Response

end
end KPZ
