module

public import KPZ.ObservedPaths.Observation

@[expose] public section

namespace KPZ.ObservedPaths

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Intervals Response Response.Exposure Response.Meeting

variable {x y z i j k : ℤ} {a b : Move} {w u p q : List Move} {r s : History}
  {B : Box} {ω : Slice} {t N : ℝ≥0} {ξ : Timeline} {n : ℕ}

open BoxBounds (clocksAt)
open RealMotion (Sound)

variable {J : Prices} {d : ℝ}

def Route (G : Finset (Cut N)) (L : (G → ℤ) → ℕ → Prop) (ξ : Timeline)
    (y : ℤ) (u : List Move) :=
  Segment (clocksAt ξ N) y u ∧ ∃ f : G → List Move,
    (∀ i, Before y u (clocksAt ξ i.val.val) (f i)) ∧
    L (fun i => endpoint y (f i)) (score u)

def Ordinary (G : Finset (Cut N)) (L : (G → ℤ) → ℕ → Prop) (ξ : Timeline) :=
  ∃ y u, Route G L ξ y u

def Apart (x : ℤ) (w : List Move) (y : ℤ) (u : List Move) (ω : Slice) :=
  ∀ᶠ B : Box in atTop, ¬Meets x w y u (ω B)

def Avoiding (J : Prices) (G : Finset (Cut N)) (L : (G → ℤ) → ℕ → Prop) (ξ : Timeline) :=
  ∃ x w y u, Wins J x w (clocksAt ξ N) ∧ Route G L ξ y u ∧ Apart x w y u (clocksAt ξ N)

theorem measurable_apart (x : ℤ) (w : List Move) (y : ℤ) (u : List Move) :
    MeasurableSet {ω | Apart x w y u ω} := by
  simp only [Apart,eventually_atTop,Set.ofPred_exists,Set.ofPred_forall]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun B => MeasurableSet.iInter fun _ =>
    (measurable_history {r | ¬Meets x w y u r}).preimage (measurable_pi_apply B)

variable {X : Type*} [MeasurableSpace X]
  {G : Finset (Cut N)} {D : X → (G → ℤ) → ℕ → Prop} {ρ : X → Timeline}

theorem measurable_route (h : Measurable ρ)
    (hD : ∀ z k, MeasurableSet {a | D a z k}) (y : ℤ) (u : List Move) :
    MeasurableSet {a | Route G (D a) (ρ a) y u} := by
  simp only [Route,Set.ofPred_and,Set.ofPred_exists,Set.ofPred_forall]
  exact ((Segment.measurable y u).preimage ((measurable_clock _).comp h)).inter
    (MeasurableSet.iUnion fun f => (MeasurableSet.iInter fun i =>
      (measurable_before y u (f i)).preimage ((measurable_clock _).comp h)).inter (hD _ _))

theorem measurable_ordinary (h : Measurable ρ) (hD : ∀ z k, MeasurableSet {a | D a z k}) :
    MeasurableSet {a | Ordinary G (D a) (ρ a)} := by
  simp only [Ordinary,Set.ofPred_exists]
  exact MeasurableSet.iUnion fun y => MeasurableSet.iUnion (measurable_route h hD y)

theorem Exterior.avoiding {P : X → Prices} (hP : Exterior P) (h : Measurable ρ)
    (hD : ∀ z k, MeasurableSet {a | D a z k}) :
    MeasurableSet {a | Avoiding (P a) G (D a) (ρ a)} := by
  simp only [Avoiding,Set.ofPred_exists,Set.ofPred_and]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun _ => (hP.wins ((measurable_clock _).comp h) _ _).inter
      ((measurable_route h hD _ _).inter
      ((measurable_apart _ _ _ _).preimage ((measurable_clock _).comp h)))

theorem measurable_avoiding (J : Prices) (h : Measurable ρ)
    (hD : ∀ z k, MeasurableSet {a | D a z k}) :
    MeasurableSet {a | Avoiding J G (D a) (ρ a)} :=
  (exterior_const J).avoiding h hD

end
end KPZ.ObservedPaths
