module

public import KPZ.Jump.Difference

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

def localOutput (τ : Time) (l r : ℝ) (w : Pair) : Line :=
  ⟨fun y => sSup (offer τ w y '' Icc l r), by
    exact isCompact_Icc.continuous_sSup (f := fun y x => offer τ w y x)
      (continuous_offer continuous_const continuous_const continuous_fst continuous_snd)⟩

theorem output_value (τ : Time) (l r : ℝ) (w : Pair) (y : ℝ) :
    localOutput τ l r w y = sSup (offer τ w y '' Icc l r) := rfl

@[fun_prop] theorem measurable_localOutput (τ : Time) (l r : ℝ) :
    Measurable (localOutput τ l r) :=
  ContinuousMap.measurable_iff_eval.mpr fun y =>
    (isCompact_Icc.continuous_sSup (f := fun w x => offer τ w y x)
      (continuous_offer continuous_const continuous_fst continuous_const continuous_snd)).measurable

theorem achieved (τ : Time) (hl : l ≤ r) (w : Pair) (y : ℝ) :
    IsGreatest (offer τ w y '' Icc l r) (localOutput τ l r w y) := by
  have hc : Continuous (offer τ w y) := continuous_offer continuous_const
    continuous_const continuous_const continuous_id
  obtain ⟨x,hx,he⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hl) hc.continuousOn
  have hi : IsGreatest (offer τ w y '' Icc l r) (offer τ w y x) := by
    refine ⟨⟨x,hx,rfl⟩,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact he hz
  rw [output_value,hi.csSup_eq]
  exact hi

theorem local_shift (hl : l ≤ r) (τ : Time) (y : ℝ)
    (h : ∀ x ∈ Icc l r, f x = g x + c) (F : Passage) :
    localOutput τ l r (f,F) y = localOutput τ l r (g,F) y + c := by
  have hg := achieved τ hl (g,F) y
  have he (x) (hx : x ∈ Icc l r) :
      offer τ (f,F) y x = offer τ (g,F) y x + c := by
    simp only [offer,h x hx];ring
  apply (achieved τ hl (f,F) y).unique
  constructor
  · obtain ⟨x,hx,hx'⟩ := hg.1
    exact ⟨x,hx,(he _ hx).trans (congrArg (·+c) hx')⟩
  rintro _ ⟨x,hx,rfl⟩
  rw [he _ hx]
  exact add_le_add (hg.2 ⟨x,hx,rfl⟩) le_rfl

abbrev Observation := ℝ × Line

def observe (τ : Time) (a b : ℝ) (g : Line) (w : Pair) : Observation :=
  (gain τ g a w,pin a b (Profiles.evolve τ (addDrift g w)))

def localView (τ : Time) (l r a b : ℝ) (g : Line) (w : Pair) : Observation :=
  let Y := localOutput τ l r (addDrift g w)
  (Y a - (w.1 a + g a),pin a b Y)

@[fun_prop] theorem measurable_observe (τ : Time) (a b : ℝ) (g : Line) :
    Measurable (observe τ a b g) :=
  (measurable_gain _ _ _).prodMk ((measurable_pin _ _).comp
    ((measurable_evolve _).comp (continuous_addDrift _).measurable))

@[fun_prop] theorem measurable_localView (τ : Time) (l r a b : ℝ) (g : Line) :
    Measurable (localView τ l r a b g) := by
  have he := (measurable_localOutput τ l r).comp (continuous_addDrift g).measurable
  exact (((continuous_eval_const a).measurable.comp he).sub
    (((continuous_eval_const a).measurable.comp measurable_fst).add measurable_const)).prodMk
    ((measurable_pin _ _).comp he)

theorem local_observe (hab : a ≤ b) (hla : l ≤ a) (hbr : b ≤ r)
    (F G : Passage) (g : Line)
    (h : ∀ y ∈ Icc a b, Profiles.evolve τ (f+g,F) y =
      sSup (offer τ (f+g,G) y '' Icc l r)) :
    observe τ a b g (f,F) = localView τ l r a b g (pin l r f,G) := by
  have hi (x) (hx : x ∈ Icc l r) : (f+g) x = (pin l r f + g) x + f l := by
    simp only [ContinuousMap.add_apply,pin_inside hx];ring
  have he (y) (hy : y ∈ Icc a b) :
      Profiles.evolve τ (f+g,F) y = localOutput τ l r (pin l r f+g,G) y + f l :=
    (h _ hy).trans (local_shift (hla.trans (hab.trans hbr)) τ y hi G)
  refine Prod.ext ?_ (pin_increment hab he)
  simp only [observe,gain,localView,addDrift,he _ (left_mem_Icc.mpr hab),
    pin_inside (show a ∈ Icc l r from ⟨hla,hab.trans hbr⟩)]
  ring

end
end KPZ.Jump
