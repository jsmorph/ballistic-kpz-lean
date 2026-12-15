module

public import KPZ.Jump.Control.Oscillation
public import KPZ.Brownian.Unique
public import KPZ.IndependentProducts

@[expose] public section

namespace KPZ.JointLaw.Branch

open MeasureTheory ProbabilityTheory Filter Real Set Topology
open scoped NNReal ENNReal
noncomputable section

open Profiles Drift

variable {σ : LineLaw} {z s t u v a b r d p q : ℝ} {m n : ℕ}

abbrev Tri (α : Type) := α × α × α

abbrev triple {α : Type} [MeasurableSpace α] (μ : Measure α) : Measure (Tri α) :=
  μ.prod (μ.prod μ)

def lift {α β : Type} (f : α → β) : Tri α → Tri β := Prod.map f (Prod.map f f)

@[fun_prop] theorem measurable_lift {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : Measurable f) : Measurable (lift f) :=
  hf.prodMap (hf.prodMap hf)

theorem lift_law {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [SFinite μ] {ν : Measure β} {f : α → β}
    (hf : MeasurePreserving f μ ν) : MeasurePreserving (lift f) (triple μ) (triple ν) :=
  hf.prod (hf.prod hf)

abbrev past (z t : ℝ) := lift (Jump.pin (z-t) z)

abbrev pos (z t : ℝ) := lift (Drift.gap (z-t) z)

abbrev step (z s t : ℝ) := lift (Drift.gap (z-t) (z-s))

abbrev normal (t : ℝ) := gaussianReal 0 (2*t.toNNReal)

theorem gap_length (h : Brownian.Law σ 2) (hst : s ≤ t) :
    MeasurePreserving (Drift.gap s t) (σ : Measure Line) (normal (t-s)) :=
  gap_law h hst

theorem pos_law (h : Brownian.Law σ 2) (z : ℝ) (ht : 0 ≤ t) :
    MeasurePreserving (pos z t) (triple (σ : Measure Line)) (triple (normal t)) := by
  apply lift_law
  simpa using gap_length h (show z-t ≤ z by linarith)

theorem step_law (h : Brownian.Law σ 2) (z : ℝ) (hst : s ≤ t) :
    MeasurePreserving (step z s t) (triple (σ : Measure Line)) (triple (normal (t-s))) := by
  apply lift_law
  simpa using gap_length h (show z-t ≤ z-s by linarith)

theorem pos_add (z s t : ℝ) (ω : Tri Line) : pos z t ω = pos z s ω + step z s t ω := by
  ext <;> simp [pos,step,lift,Drift.gap,sub_add_sub_cancel]

theorem pos_past (z : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ω : Tri Line) :
    pos z s (past z t ω) = pos z s ω := by
  have ha : z ∈ Icc (z-t) z := ⟨by linarith,le_rfl⟩
  have hb : z-s ∈ Icc (z-t) z := ⟨by linarith,by linarith⟩
  ext <;> simp [pos,past,lift,Drift.gap,Jump.pin_inside ha,Jump.pin_inside hb]

theorem past_step_indep (h : Brownian.Law σ 2) (z : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    IndepFun (past z s) (step z s t) (triple (σ : Measure Line)) := by
  have hi := Jump.independent h (a := ![z-t,z-s]) (b := ![z-s,z])
    (by intro i;fin_cases i <;> simp <;> linarith)
    (by intro i j hij;fin_cases i <;> fin_cases j <;> simp at hij ⊢)
  have hg : Drift.gap (z-t) (z-s) = (fun f : Line => f (z-s)) ∘ Jump.pin (z-t) (z-s) := by
    funext f
    exact (Jump.pin_inside (right_mem_Icc.mpr (by linarith : z-t ≤ z-s)) f).symm
  have ht : IndepFun (Jump.pin (z-s) z) (Drift.gap (z-t) (z-s)) (σ : Measure Line) := by
    rw [hg]
    exact (hi.indepFun (show (1:Fin 2) ≠ 0 by decide)).comp measurable_id
      (continuous_eval_const _).measurable
  have h₁ := Jump.measurable_pin (z-s) z
  have h₂ := (continuous_gap (z-t) (z-s)).measurable
  exact independent_products ht (independent_products ht ht h₁ h₂ h₁ h₂) h₁ h₂
    (h₁.prodMap h₁) (h₂.prodMap h₂)

theorem decompose (h : Brownian.Law σ 2) (z : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    MeasurePreserving (fun ω => (past z s ω, step z s t ω)) (triple (σ : Measure Line))
      (((triple (σ : Measure Line)).map (past z s)).prod (triple (normal (t-s)))) := by
  have hp := measurable_lift (Jump.measurable_pin (z-s) z)
  have ht := step_law h z hst
  refine ⟨hp.prodMk ht.measurable,?_⟩
  rw [(past_step_indep h z hs hst).map_prod_eq_prod_map_map hp.aemeasurable
    ht.measurable.aemeasurable,ht.map_eq]

end
end KPZ.JointLaw.Branch
