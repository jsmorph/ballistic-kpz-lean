module

public import KPZ.Hull.Lower

@[expose] public section

namespace KPZ.Realize

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Tests Hull

def short (A x : ℝ) := if A < |x| then 0 else x

def excess (A x : ℝ) := Lattice.high A |x|

theorem short_measurable (A : ℝ) : Measurable (short A) := by
  have h : MeasurableSet {x : ℝ | A < |x|} :=
    measurableSet_lt measurable_const (by fun_prop : Measurable (fun x : ℝ => |x|))
  exact Measurable.ite h measurable_const measurable_id

theorem excess_measurable (A : ℝ) : Measurable (excess A) :=
  (Lattice.high_measurable _).comp (by fun_prop : Measurable (fun x : ℝ => |x|))

theorem excess_nonneg (A x : ℝ) : 0 ≤ excess A x := by
  unfold excess Lattice.high
  split <;> simp

theorem short_bound {A : ℝ} (hA : 0 ≤ A) (x : ℝ) : |short A x| ≤ A := by
  unfold short
  split <;> simp_all

theorem short_abs (A x : ℝ) : |short A x| ≤ |x| := by
  unfold short
  split <;> simp

theorem short_error (A x : ℝ) : |short A x-x| = excess A x := by
  unfold short excess Lattice.high
  split <;> simp

variable {c : Setup} {P t r : ℕ} {A M : ℝ}

theorem excess_integrable (a : Strategy c P t r) (A : ℝ) :
    Integrable (excess A ∘ a.q) (inputs c.Λ) := by
  refine a.iq.mono ((excess_measurable A).comp a.mq).aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  simp only [Function.comp_apply,Real.norm_eq_abs,excess,Lattice.high]
  split <;> simp

def clip (a : Strategy c P t r) (A : ℝ) : Strategy c P t r where
  j := a.j
  q := short A ∘ a.q
  e := fun ω => a.e ω + excess A (a.q ω)
  mj := a.mj
  mq := (short_measurable _).comp a.mq
  me := a.me.add ((excess_measurable _).comp a.mq)
  uj := a.uj
  uq := a.uq.comp _
  ue := fun ω η h => congrArg₂ (·+·) (a.ue ω η h)
    (congrArg _ (a.uq.mono Set.inter_subset_left ω η h))
  iq := a.iq.mono ((short_measurable _).comp a.mq).aestronglyMeasurable
    (ae_of_all _ fun _ => by rw [Real.norm_eq_abs,Real.norm_eq_abs]; exact short_abs _ _)
  ie := a.ie.add (excess_integrable _ _)
  nonneg := fun ω => add_nonneg (a.nonneg ω) (excess_nonneg _ _)
  time := a.time
  bound := a.bound
  path := fun ω => (a.path ω).mono (by
    rw [Function.comp_apply]
    linarith only [(abs_le.mp (short_error A (a.q ω)).le).1]) (Set.Subset.refl _)

theorem clip_bounds {a : Strategy c P t r} (ha : Controlled a M) (hM : 0 ≤ M) (hA : 0 < A) :
    (clip a A).meanQ ≤ a.meanQ+2*M/A ∧ (clip a A).meanE ≤ a.meanE+2*M/A := by
  have he : (∫ ω, excess A (a.q ω) ∂inputs c.Λ) ≤ 2*M/A :=
    (Tail.high ha a.iq.abs hM hA).2
  have hi : Integrable (fun ω => excess A (a.q ω)) (inputs c.Λ) := excess_integrable _ _
  constructor
  · have h (ω : Inputs) : (clip a A).q ω ≤ a.q ω + excess A (a.q ω) := by
      change short A (a.q ω) ≤ _
      linarith only [(abs_le.mp (short_error A (a.q ω)).le).2]
    have hq : Integrable (fun ω => a.q ω + excess A (a.q ω)) (inputs c.Λ) := a.iq.add hi
    apply (integral_mono (clip a A).iq hq h).trans
    rw [integral_add a.iq hi]
    exact add_le_add le_rfl he
  simp only [Strategy.meanE,clip,integral_add a.ie hi]
  exact add_le_add le_rfl he

end
end KPZ.Realize
