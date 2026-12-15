module

public import KPZ.Response.PanelRamp

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Harris ProbabilityTheory

namespace Ramp

open Exposure

structure Probe (n : ℕ) where
  panel : Fin n
  region : Box
  success : Set History

namespace Probe

variable {n : ℕ} {B : Box} {t : ℝ≥0}

def event (p : Probe n) : Set History := restrict p.region ⁻¹' p.success

def value (B : Box) (t : ℝ≥0) (p : Probe n) (s : History) :=
  hit p.event s - (historyLaw B t).real p.event

def signal (B : Box) (t : ℝ≥0) (p : Probe n) := centered B t p.panel p.event

def Apart (p q : Probe n) : Prop := p.panel ≠ q.panel ∨ Disjoint p.region q.region

variable {p q : Probe n}

theorem probability (h : p.region ⊆ B) (t : ℝ≥0) :
    (historyLaw B t).real p.event = (historyLaw p.region t).real p.success := by
  have hp : MeasurePreserving (restrict p.region) (historyLaw B t) (historyLaw p.region t) :=
    ⟨.of_discrete,restrict_historyLaw h t⟩
  exact hp.measureReal_preimage MeasurableSet.of_discrete.nullMeasurableSet

theorem centered_mean (B : Box) (t : ℝ≥0) (p : Probe n) :
    (∫ s, value B t p s ∂historyLaw B t) = 0 := by
  unfold value
  rw [integral_sub ((hit_bounds _).integrable _) (integrable_const _),
    hit_mean MeasurableSet.of_discrete,integral_const,probReal_univ,one_smul,sub_self]

theorem value_independent (hp : p.region ⊆ B) (hq : q.region ⊆ B) (t : ℝ≥0)
    (h : Disjoint p.region q.region) :
    IndepFun (value B t p) (value B t q) (historyLaw B t) := by
  let g (P : Probe n) (r : History) := hit P.success r - (historyLaw B t).real P.event
  have he (P : Probe n) : value B t P = g P ∘ restrict P.region := by
    ext1 s
    by_cases hs : restrict P.region s ∈ P.success
    · simp [g,value,hit,hs,show s ∈ P.event from hs]
    · simp [g,value,hit,hs,show s ∉ P.event from hs]
  rw [he,he]
  exact (Harris.separated hp hq h t).comp Measurable.of_discrete Measurable.of_discrete

theorem product_bound (B : Box) (t : ℝ≥0) (p q : Probe n) (r : Sequence n) :
    |signal B t p r * signal B t q r| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (centered_bound _ _ _ _ _)).trans
    (centered_bound _ _ _ _ _)

theorem product_int (B : Box) (t : ℝ≥0) (p q : Probe n) :
    Integrable (fun r => signal B t p r * signal B t q r) (law B t n) :=
  Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
    (ae_of_all _ fun r => by rw [Real.norm_eq_abs]; exact product_bound B t p q r)

theorem product_le (B : Box) (t : ℝ≥0) (p q : Probe n) :
    (∫ r, signal B t p r * signal B t q r ∂law B t n) ≤ 1 := by
  simpa using integral_mono (product_int B t p q) (integrable_const (1:ℝ))
    (fun r => (le_abs_self _).trans (product_bound B t p q r))

theorem apart_le (hp : p.region ⊆ B) (hq : q.region ⊆ B) (t : ℝ≥0) (h : Apart p q) :
    (∫ r, signal B t p r * signal B t q r ∂law B t n) ≤ 0 := by
  rw [← integral_zero (μ := law B t n) (G := ℝ)]
  apply swap_integral p.panel (product_int B t p q) (integrable_const _)
  intro r
  rw [integral_zero]
  simp only [signal,centered,Function.update_self]
  by_cases he : q.panel = p.panel
  · have hi := value_independent hp hq t (h.resolve_left (not_not.mpr he.symm))
    have hI := hi.integral_mul_eq_mul_integral Measurable.of_discrete.aestronglyMeasurable
      Measurable.of_discrete.aestronglyMeasurable
    simp only [Pi.mul_apply,centered_mean,zero_mul] at hI
    rw [he]
    simp only [Function.update_self]
    exact hI.le
  · simp only [Function.update_of_ne he]
    rw [integral_mul_const]
    change (∫ s, value B t p s ∂historyLaw B t) * _ ≤ _
    rw [centered_mean,zero_mul]

end Probe

end Ramp

end Response

end
end KPZ
