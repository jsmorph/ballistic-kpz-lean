module

public import KPZ.ObservedPaths.Left
public import KPZ.RealMotion.Clocks

@[expose] public section

namespace KPZ.ObservedPaths

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Intervals Response Response.Exposure Response.Meeting

variable {x y z i j k : ℤ} {a b : Move} {w u p q : List Move} {r s : History}
  {B : Box} {ω : Slice} {t N : ℝ≥0} {ξ : Timeline} {n : ℕ}

def Wins (J : Prices) (x : ℤ) (w : List Move) (ω : Slice) :=
  ∀ᶠ B : Box in atTop, Winner J x w (ω B)

def Optimum (J : Prices) (x : ℤ) (w : List Move) (ω : Slice) :=
  x ∈ J.starts ∧ Segment ω x w ∧
    ∀ y ∈ J.starts, ∀ u, Segment ω y u → J.total y u ≤ J.total x w

variable {J : Prices}

theorem contains {A : Box} (h : inside A x w) (ha : A ⊆ B) : inside B x w := by
  induction w generalizing x with
  | nil => exact ha h
  | cons a w ih => exact ⟨ha h.1,ih h.2⟩

theorem contains_eventually (x : ℤ) (w : List Move) :
    ∀ᶠ B : Box in atTop, inside B x w := by
  filter_upwards [eventually_ge_atTop (window 0 (x.natAbs+w.length))] with B hB
  exact contains (inside.of_length (by intro z hz; rw [mem_window] at hz ⊢; omega)) hB

theorem all_inside (hd : FiniteDepth ω x) :
    ∀ᶠ B : Box in atTop, ∀ w, Segment ω x w ∨ Path (ω B) x w → inside B x w := by
  obtain ⟨m,hm⟩ := hd
  filter_upwards [eventually_ge_atTop (window 0 (x.natAbs+m))] with B hB w hw
  have hl : w.length ≤ m := by
    rcases hw with hw|hw
    · obtain ⟨A,ha⟩ := Filter.Eventually.exists hw
      exact ha.le_depth.trans (hm A)
    exact hw.le_depth.trans (hm B)
  exact contains (inside.of_length (by intro z hz; rw [mem_window] at hz ⊢; omega)) hB

theorem stable (hc : Consistent ω) (hd : ∀ i, FiniteDepth ω i) (J : Prices) :
    ∀ᶠ B : Box in atTop, ∀ i ∈ J.starts, ∀ w, Segment ω i w ↔ Path (ω B) i w := by
  apply (eventually_all_finite J.starts.finite_toSet).mpr
  intro i _
  filter_upwards [all_inside (hd i)] with B hb w
  exact ⟨fun hw => hw.at_box hc (hb w (Or.inl hw)),
    fun hw => (hb w (Or.inr hw)).segment hc hw⟩

theorem wins_exists (hc : Consistent ω) (hd : ∀ i, FiniteDepth ω i) (J : Prices) :
    ∃ x w, Wins J x w ω := by
  obtain ⟨B,hB⟩ := (stable hc hd J).exists
  obtain ⟨x,w,hx,hp,hm⟩ := winner_exists J (ω B)
  refine ⟨x,w,?_⟩
  filter_upwards [stable hc hd J] with A hA
  exact ⟨hx,(hA x hx w).mp ((hB x hx w).mpr hp),fun i hi u hu =>
    hm i hi u ((hB i hi u).mp ((hA i hi u).mpr hu))⟩

theorem Wins.unique (h : Wins J x w ω) (g : Wins J y u ω) : x = y ∧ w = u := by
  obtain ⟨_,hw,hu⟩ := (h.and g).exists
  exact hw.unique hu

theorem Wins.optimum (h : Wins J x w ω) : Optimum J x w ω := by
  refine ⟨h.exists.choose_spec.1,h.mono fun _ h => h.2.1,fun y hy u hu => ?_⟩
  obtain ⟨_,hw,hv⟩ := (h.and hu).exists
  exact hw.maximal.2.2 _ hy _ hv

theorem Optimum.boxes (h : Optimum J x w ω) (hc : Consistent ω)
    (hd : ∀ i, FiniteDepth ω i) :
    ∀ᶠ B : Box in atTop, Maximal J x w (ω B) := by
  filter_upwards [stable hc hd J,h.2.1] with B hb hw
  exact ⟨h.1,hw,fun i hi u hu => h.2.2 _ hi _ ((hb i hi u).mpr hu)⟩

variable {X : Type*} [MeasurableSpace X] {P : X → Prices}

structure Exterior (P : X → Prices) : Prop where
  starts : ∀ x, MeasurableSet {a | x ∈ (P a).starts}
  total : ∀ x w, Measurable (fun a => (P a).total x w)

theorem exterior_const (J : Prices) : Exterior (fun _ : X => J) :=
  ⟨fun _ => MeasurableSet.const _,fun _ _ => measurable_const⟩

theorem Exterior.comp {Y : Type*} [MeasurableSpace Y] {g : Y → X}
    (h : Exterior P) (hg : Measurable g) : Exterior (P ∘ g) :=
  ⟨fun x => hg (h.starts x),fun x w => (h.total x w).comp hg⟩

theorem Exterior.winner (h : Exterior P) {f : X → History} (hf : Measurable f)
    (x : ℤ) (w : List Move) : MeasurableSet {a | Winner (P a) x w (f a)} := by
  have hp (y : ℤ) (u : List Move) : MeasurableSet {a | Path (f a) y u} :=
    hf (measurable_history {r | Path r y u})
  simp only [Winner,Set.ofPred_and,Set.ofPred_forall]
  refine (h.starts x).inter ((hp x w).inter (MeasurableSet.iInter fun y =>
    MeasurableSet.imp (h.starts y) ?_))
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun u => MeasurableSet.imp (hp y u) ?_
  simp only [rank_order,Set.ofPred_or,Set.ofPred_and]
  exact (measurableSet_lt (h.total y u) (h.total x w)).union
    ((measurableSet_eq_fun (h.total y u) (h.total x w)).inter
      ((MeasurableSet.const _).union ((MeasurableSet.const _).inter (MeasurableSet.const _))))

theorem Exterior.wins (h : Exterior P) {f : X → Slice} (hf : Measurable f)
    (x : ℤ) (w : List Move) : MeasurableSet {a | Wins (P a) x w (f a)} := by
  simp only [Wins,eventually_atTop,Set.ofPred_exists,Set.ofPred_forall]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun B => MeasurableSet.iInter fun _ =>
    h.winner ((measurable_pi_apply B).comp hf) x w

end
end KPZ.ObservedPaths
