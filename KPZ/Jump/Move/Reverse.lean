module

public import KPZ.Jump.Move.Renew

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

def dualStep (τ : Time) (w : Pair) : Duo := (-Profiles.evolve τ w,-w.1)

@[fun_prop] theorem measurable_dualStep (τ : Time) : Measurable (dualStep τ) := by
  unfold dualStep;fun_prop

theorem anchor_pin (l : ℝ) (w : Duo) : anchor l (Flat.pin w) = anchor l w := by
  ext <;> simp [anchor,Flat.pin,rebase_apply]

theorem dual_law (h : Brownian.Law σ 2) (ha : Flat.Adjoint σ ν) (τ : Time) (l : ℝ) :
    MeasurePreserving (anchor l ∘ dualStep τ) (σ.prod ν : Measure Pair) (source σ ν τ l) := by
  have he : anchor l ∘ dualStep τ =
      (anchor l ∘ (Flat.pin ∘ Flat.against τ)) ∘ Flat.sign := by
    funext w
    simp [anchor_pin,Flat.against,Flat.back,Flat.sign,dualStep]
  have hi := Flat.measurable_pin.comp (Flat.measurable_against τ)
  refine ⟨(continuous_anchor _).measurable.comp (measurable_dualStep _),?_⟩
  rw [he,← Measure.map_map ((continuous_anchor l).measurable.comp hi) Flat.measurable_sign,
    (Flat.sign_law h ν).map_eq,← Measure.map_map (continuous_anchor l).measurable hi,
    ← (ha τ).map_eq,Measure.map_map (continuous_anchor l).measurable (Flat.measurable_along τ)]
  rfl

def reverseView (l z r : ℝ) (w : Views) : Duo × Line :=
  let o := w.2.2 l
  ((-rebase w.2.2 o,-portion z r (rebase w.1 o)),-rebase w.2.1 o)

def newRight (τ : Time) (d a b : ℝ) (w : Duo × Passage) :=
  -portion a b (fresh τ d a b (-w.1.2) w.2)

@[fun_prop] theorem measurable_reverseView (l z r : ℝ) : Measurable (reverseView l z r) := by
  unfold reverseView rebase;fun_prop

@[fun_prop] theorem measurable_newRight (τ : Time) (d a b : ℝ) :
    Measurable (newRight τ d a b) := by unfold newRight fresh;fun_prop

theorem neg_rebase (f : Line) (x : ℝ) : rebase (-f) (-x) = -rebase f x := by
  ext; simp [rebase_apply]; ring

theorem portion_neg (a b : ℝ) (f : Line) : portion a b (-f) = -portion a b f := rfl

theorem cut_dual (τ : Time) (l e z r : ℝ) (w : Pair) :
    cut l e z r (anchor l (dualStep τ w)) =
      (-rebase (portion l e (Profiles.evolve τ w)) (Profiles.evolve τ w l),
        -portion z r (rebase w.1 (Profiles.evolve τ w l))) := by
  simp only [anchor,dualStep,cut,ContinuousMap.neg_apply,neg_rebase,portion_neg,portion_rebase]

theorem Fresh.right (h : Fresh σ ν τ d a b l e ε)
    (hb : Brownian.Law σ 2) (ha : Flat.Adjoint σ ν)
    (hle : l ≤ e) (hl : z ≤ a-d) (hr : b+d ≤ r) (hab : a-d ≤ b+d) :
    Renew (source σ ν τ l) ν (cut l e z r) (fun w => portion a b w.1)
      (newRight τ d a b) ε := by
  refine h.renew (dual_law hb ha _ _) (measurable_cut _ _ _ _)
    ((measurable_portion _ _).comp measurable_fst) (measurable_newRight _ _ _ _)
    (measurable_reverseView l z r) ?_ ?_
  · intro w
    simp only [reverseView,views,portion_inside (left_mem_Icc.mpr hle),Function.comp_apply,cut_dual]
    simp only [anchor,dualStep,ContinuousMap.neg_apply,neg_rebase,portion_neg,portion_rebase]
  intro w F
  simp only [reverseView,replace,newRight,portion_inside (left_mem_Icc.mpr hle),
    Function.comp_apply,cut_dual,neg_neg,fresh_rebase hl hr hab]
  rfl

end
end KPZ.Jump
