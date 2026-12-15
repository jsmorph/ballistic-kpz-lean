module

public import KPZ.Jump.Gap.Window

@[expose] public section

namespace KPZ.Jump

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Comparison.Endpoint Set
open ProbabilityTheory Spatial

variable {F : Passage} {ν : FieldLaw} {σ : LineLaw} {τ : Time} {w : Pair} {f g : Line}
  {a b c d e l p q r s t u v x y z α β δ ε η : ℝ}
  {B C D H K L M N Q R U X Y Z : ℝ} {A T V : ℝ≥0} {i j n m k : ℕ}
open Response (NormBound)

def incrementLaw (z a : ℝ) := gaussianReal 0 (2*(a-z).toNNReal)

instance (z a : ℝ) : IsProbabilityMeasure (incrementLaw z a) := by
  unfold incrementLaw
  infer_instance

def pinned (σ : LineLaw) (l z : ℝ) := (σ : Measure Line).map (pin l z)

instance (σ : LineLaw) (l z : ℝ) : IsProbabilityMeasure (pinned σ l z) :=
  ⟨by rw [pinned,Measure.map_apply (measurable_pin _ _) MeasurableSet.univ]; simp⟩

theorem pinned_law (σ : LineLaw) (l z : ℝ) :
    MeasurePreserving (pin l z) (σ : Measure Line) (pinned σ l z) :=
  ⟨measurable_pin _ _,rfl⟩

theorem split_input (h : Brownian.Law σ 2)
    (hl : l ≤ z) (hz : z ≤ a) (hr : a ≤ r) :
    MeasurePreserving (fun f => ((pin l z f,Drift.gap z a f),pin a r f))
      (σ : Measure Line) (((pinned σ l z).prod (incrementLaw z a)).prod (pinned σ a r)) := by
  let A := ![l,z,a]
  let B := ![z,a,r]
  have hi := independent h (a := A) (b := B)
    (by intro i;fin_cases i <;> first | exact hl | exact hz | exact hr)
    (by intro i j hij;fin_cases i <;> fin_cases j <;> simp [A,B,hz] at hij ⊢)
  have hg : Drift.gap z a = (fun f : Line => f a) ∘ pin z a := by
    funext f
    exact (pin_inside (right_mem_Icc.mpr hz) f).symm
  have h₁ : IndepFun (pin l z) (Drift.gap z a) (σ : Measure Line) := by
    rw [hg]
    exact (hi.indepFun (show (0:Fin 3) ≠ 1 by decide)).comp measurable_id
      (continuous_eval_const _).measurable
  have h₂ : IndepFun (fun f => (pin l z f,Drift.gap z a f)) (pin a r) (σ : Measure Line) := by
    rw [hg]
    exact (hi.indepFun_prodMk (fun i => measurable_pin _ _) 0 1 2 (by decide) (by decide)).comp
      (measurable_fst.prodMk ((continuous_eval_const a).measurable.comp measurable_snd)) measurable_id
  have h₃ := measurable_pin l z
  have h₄ := (continuous_gap z a).measurable
  have h₅ := measurable_pin a r
  refine ⟨(h₃.prodMk h₄).prodMk h₅,?_⟩
  rw [h₂.map_prod_eq_prod_map_map (h₃.prodMk h₄).aemeasurable h₅.aemeasurable,
    h₁.map_prod_eq_prod_map_map h₃.aemeasurable h₄.aemeasurable,(gap_law h hz).map_eq]
  rfl

abbrev Split := (Line × ℝ) × Pair

def splitLaw (σ : LineLaw) (ν : FieldLaw) (z a : ℝ) : Measure Split :=
  ((σ : Measure Line).prod (incrementLaw z a)).prod (σ.prod ν)

instance (σ : LineLaw) (ν : FieldLaw) (z a : ℝ) :
    IsProbabilityMeasure (splitLaw σ ν z a) := by
  unfold splitLaw
  infer_instance

theorem split_mean (h : Brownian.Law σ 2) (ν : FieldLaw)
    (hl : l ≤ z) (hz : z ≤ a) (hr : a ≤ r)
    {φ : Split → ℝ} (hφ : Measurable φ) :
    (∫ w, φ ((pin l z w.1,Drift.gap z a w.1),(pin a r w.1,w.2)) ∂(σ.prod ν : Measure Pair)) =
      ∫ w, φ ((pin l z w.1.1,w.1.2),(pin a r w.2.1,w.2.2)) ∂splitLaw σ ν z a := by
  have h₁ := (measurePreserving_prodAssoc _ _ _).comp
    ((split_input h hl hz hr).prod (MeasurePreserving.id (ν : Measure Passage)))
  have h₂ := ((pinned_law σ l z).prod (MeasurePreserving.id (incrementLaw z a))).prod
    ((pinned_law σ a r).prod (MeasurePreserving.id (ν : Measure Passage)))
  exact (mean_map h₁ hφ).trans (mean_map h₂ hφ).symm

end
end KPZ.Jump
