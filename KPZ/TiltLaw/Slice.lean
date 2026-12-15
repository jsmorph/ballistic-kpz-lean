module

public import KPZ.TiltLaw.Invariant
public import KPZ.IndependentProducts

@[expose] public section

namespace KPZ.TiltLaw

open MeasureTheory ProbabilityTheory Filter Topology Real
open Profiles
open scoped NNReal ENNReal
noncomputable section

open Drift Equilibrium KPZDirectedLandscape
open scoped Intrinsic
variable {ρ : ProbabilityMeasure Profile} {κ : ℕ → ℕ}
  {ν : FieldLaw} {σ : LineLaw} {A₀ W₀ : Curve} {τ : Time} {f g d : Line}
  {a b c C D K L M p q r u x y z δ ε η : ℝ} {A T V : ℝ≥0} {w : Pair}
  {n m j : ℕ}

open Intrinsic
variable {s t : ℝ} {α β : Time} {F : Passage}

def atTimes (s t : ℝ) (hst : s < t) : C(R4up,R4up) :=
  ⟨fun z => ⟨(z.val.1,s,z.val.2.2.1,t),hst⟩,by fun_prop⟩

def slice (s t : ℝ) (hst : s < t) (F : Passage) : Passage :=
  F.comp (atTimes s t hst)

@[fun_prop] theorem measurable_slice (hst : s < t) : Measurable (slice s t hst) :=
  (ContinuousMap.continuous_precomp _).measurable

theorem slice_two (hs : 0 < s) (ht : s < t) (hi : slab_independent ν) :
    IndepFun (slice 0 s hs) (slice s t ht) (ν : Measure Passage) := by
  let a : Fin 2 → ℝ := ![0,s]
  let b : Fin 2 → ℝ := ![s,t]
  have hab (i : Fin 2) : a i < b i := by fin_cases i <;> assumption
  have hd : Pairwise (fun i j => Disjoint (Set.Ioo (a i) (b i)) (Set.Ioo (a j) (b j))) := by
    have h : Disjoint (Set.Ioo 0 s) (Set.Ioo s t) :=
      Set.disjoint_left.mpr fun _ h₁ h₂ => h₁.2.not_ge h₂.1.le
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact h
    · exact h.symm
    exact (hij rfl).elim
  let e (i : Fin 2) : C(R4up,SlabPoints (a i) (b i)) :=
    ⟨fun z => ⟨atTimes _ _ (hab i) z,le_rfl,le_rfl⟩,by fun_prop⟩
  have hh := (hi 2 a b hab hd).indepFun (show (0:Fin 2) ≠ 1 by decide)
  exact hh.comp (ContinuousMap.continuous_precomp (Z := ℝ) (e 0)).measurable
    (ContinuousMap.continuous_precomp (Z := ℝ) (e 1)).measurable

def frame (τ : Time) := Prod.map (id : Line → Line) (slice 0 τ.val τ.property)

@[fun_prop] theorem measurable_frame (τ : Time) : Measurable (frame τ) :=
  measurable_id.prodMap (measurable_slice _)

theorem restricted_frame (τ : Time) (w : Pair) (n : ℕ) (y : ℝ) :
    restricted n τ (frame τ w) y = restricted n τ w y := rfl

theorem frame_localized (τ : Time) (w : Pair) :
    localized τ (frame τ w) ↔ localized τ w := Iff.rfl

theorem frame_evolve (τ : Time) (w : Pair) :
    Profiles.evolve τ (frame τ w) = Profiles.evolve τ w := rfl

theorem frame_advance (τ : Time) (p : ℝ) (w : Pair) :
    advance τ p (frame τ w) = advance τ p w := rfl

theorem frame_gain (τ : Time) (g : Line) (y : ℝ) (w : Pair) :
    gain τ g y (frame τ w) = gain τ g y w := rfl

def more (α β : Time) : Time := ⟨α.val+β.val,add_pos α.property β.property⟩

theorem later (α β : Time) : α.val < (more α β).val :=
  lt_add_of_pos_right _ β.property

def remaining (α β : Time) := slice α.val (more α β).val (later α β)

theorem remaining_eq (α β : Time) :
    remaining α β = slice 0 β.val β.property ∘ shiftField 0 α.val := by
  ext F z
  change F ⟨(z.val.1,α.val,z.val.2.2.1,α.val+β.val),_⟩ =
    F ⟨(z.val.1+0,0+α.val,z.val.2.2.1+0,β.val+α.val),_⟩
  simp [add_comm]

theorem next_independent (hi : slab_independent ν) (σ : LineLaw) (α β : Time) (p : ℝ) :
    IndepFun (advance α p) (fun w => remaining α β w.2) (σ.prod ν : Measure Pair) := by
  have h := independent_products
    (indepFun_const_right (μ := (σ : Measure Line)) (id : Line → Line) ())
    (slice_two α.property (later α β) hi) measurable_id measurable_const
    (measurable_slice _) (measurable_slice _)
  exact h.comp (measurable_advance α p) measurable_snd

end
end KPZ.TiltLaw
