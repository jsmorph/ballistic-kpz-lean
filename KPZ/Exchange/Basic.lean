module

public import KPZ.Transition.Agreement
public import KPZ.TiltLaw.Continue
public import KPZ.Flat.Products

@[expose] public section

namespace KPZ.Exchange

open MeasureTheory ProbabilityTheory Filter Topology Real Set
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Comparison.Endpoint
open scoped NNReal ENNReal
noncomputable section

variable {σ : LineLaw} {P Q R : FieldLaw} {n m : ℕ} {s t r : Time}
  {p q y x z u δ D : ℝ} {f g : Line} {F G : Passage} {w : Pair}

open Flat (Double)

def full (s : Time) (p : ℝ) (w : Pair) : Line :=
  Profiles.evolve s (addDrift (linearDrift p) w)

@[fun_prop] theorem measurable_full (s : Time) (p : ℝ) : Measurable (full s p) :=
  (measurable_evolve s).comp (continuous_addDrift _).measurable

def through (s t : Time) (p y : ℝ) (v : Double) : ℝ :=
  Profiles.evolve t (full s p v.1,v.2) y

@[fun_prop] theorem measurable_through (s t : Time) (p y : ℝ) :
    Measurable (through s t p y) := by
  unfold through
  apply (ContinuousMap.measurable_eval y).comp
  fun_prop

def blend (s t : Time) (p y : Fin n → ℝ) (v : Double) :=
  (v.1.1,fun i => through s t (p i) (y i) v)

@[fun_prop] theorem measurable_blend (s t : Time) (p y : Fin n → ℝ) :
    Measurable (blend s t p y) :=
  (measurable_fst.comp measurable_fst).prodMk
    (Measurable.of_eval fun _ => measurable_through _ _ _ _)

def middle (s r t : Time) (p y : ℝ) (v : Double) (F : Passage) : ℝ :=
  Profiles.evolve t (Profiles.evolve r (full s p v.1,F),v.2) y

@[fun_prop] theorem measurable_middle (s r t : Time) (p y : ℝ) :
    Measurable (Function.uncurry (middle s r t p y)) := by
  unfold Function.uncurry middle
  apply (ContinuousMap.measurable_eval y).comp
  fun_prop

def inserted (s r t : Time) (p y : Fin n → ℝ) (w : Double × Passage) :=
  (w.1.1.1,fun i => middle s r t (p i) (y i) w.1 w.2)

@[fun_prop] theorem measurable_inserted (s r t : Time) (p y : Fin n → ℝ) :
    Measurable (inserted s r t p y) :=
  (measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
    (Measurable.of_eval fun _ => measurable_middle _ _ _ _ _)

theorem advance_eq (s : Time) (p : ℝ) (w : Pair) (x : ℝ) :
    (TiltLaw.advance s p w + linearDrift p) x = full s p w x - full s p w 0 := by
  simp [TiltLaw.advance,TiltLaw.output,full]

end

end KPZ.Exchange
