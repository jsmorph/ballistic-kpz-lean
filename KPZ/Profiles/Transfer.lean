module

public import KPZ.Profiles.Sublinear

@[expose] public section

namespace KPZ.Profiles

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Equilibrium Fields Intervals Response
variable {ρ : ProbabilityMeasure Profile} {s t : ℝ≥0} {m n k : ℕ}
  {x y j : ℤ} {a b c₀ C A D R L p q η ε δ u v : ℝ}

open Interpolation Set
open KPZDirectedLandscape KPZDirectedLandscape.FieldProbability
variable {α d h l r u₁ u₂ : ℝ} {i : ℤ} {p₀ : ℝ≥0∞} {κ : ℕ → ℕ} {ν : FieldLaw}

open scoped Intrinsic
variable {σ : LineLaw} {A₀ W₀ : Curve} {τ : Time}

variable {p₁ : Pair} {F : Intrinsic.Passage} {f : Line}

def offer (τ : Time) (p₁ : Pair) (y x : ℝ) : ℝ :=
  p₁.1 x + fieldAt p₁.2 0 τ.val τ.property x y

@[fun_prop]
theorem continuous_offer {X : Type*} [TopologicalSpace X] {a : X → Time}
    {w : X → Pair} {x y : X → ℝ} (ha : Continuous a) (hw : Continuous w)
    (hy : Continuous y) (hx : Continuous x) :
    Continuous (fun z => offer (a z) (w z) (y z) (x z)) :=
  (hw.fst.eval hx).add (hw.snd.eval (by fun_prop))

def restricted (m : ℕ) (τ : Time) (p₁ : Pair) (y : ℝ) : ℝ :=
  sSup (offer τ p₁ y '' Icc (-(m:ℝ)) m)

@[fun_prop]
theorem continuous_restricted {X : Type*} [TopologicalSpace X] {a : X → Time}
    {w : X → Pair} {y : X → ℝ} (m : ℕ)
    (ha : Continuous a) (hw : Continuous w) (hy : Continuous y) :
    Continuous (fun z => restricted m (a z) (w z) (y z)) := by
  apply IsCompact.continuous_sSup (f := fun z x => offer (a z) (w z) (y z) x) isCompact_Icc
  exact continuous_offer (ha.comp continuous_fst) (hw.comp continuous_fst)
    (hy.comp continuous_fst) continuous_snd

theorem restricted_max (m : ℕ) (τ : Time) (p₁ : Pair) (y : ℝ) :
    IsGreatest (offer τ p₁ y '' Icc (-(m:ℝ)) m) (restricted m τ p₁ y) := by
  obtain ⟨x,hx,h⟩ := (isCompact_Icc (a := -(m:ℝ)) (b := (m:ℝ))).exists_isMaxOn
    (nonempty_Icc.mpr (by linarith [Nat.cast_nonneg (α := ℝ) m]))
    (show Continuous (offer τ p₁ y) from continuous_offer continuous_const
      continuous_const continuous_const continuous_id).continuousOn
  have he : IsGreatest (offer τ p₁ y '' Icc (-(m:ℝ)) m) (offer τ p₁ y x) := by
    refine ⟨⟨x,hx,rfl⟩,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact h hz
  rw [restricted,he.csSup_eq]
  exact he

theorem le_restricted (τ : Time) (p₁ : Pair) (y : ℝ) (hu : |u| ≤ m) :
    offer τ p₁ y u ≤ restricted m τ p₁ y :=
  (restricted_max m τ p₁ y).2 ⟨u,abs_le.mp hu,rfl⟩

theorem restricted_le (h : ∀ x : ℝ, |x| ≤ m → offer τ p₁ u x ≤ a) :
    restricted m τ p₁ u ≤ a := by
  obtain ⟨x,hx,he⟩ := (restricted_max m τ p₁ u).1
  exact he ▸ h x (abs_le.mpr hx)

theorem restricted_mono (h : m ≤ n) (τ : Time) (p₁ : Pair) (y : ℝ) :
    restricted m τ p₁ y ≤ restricted n τ p₁ y :=
  restricted_le fun _ h' => le_restricted _ _ _ (h'.trans (Nat.cast_le.mpr h))

def localized (τ : Time) (p₁ : Pair) : Prop :=
  ∀ N : ℕ, ∃ m : ℕ, ∀ n : ℕ, m ≤ n → ∀ y : ℝ, |y| ≤ N →
    restricted n τ p₁ y = restricted m τ p₁ y

theorem measurable_localized (τ : Time) : MeasurableSet {p₁ | localized τ p₁} := by
  simp only [localized,ofPred_forall,ofPred_exists]
  refine MeasurableSet.iInter fun N => MeasurableSet.iUnion fun m =>
    MeasurableSet.iInter fun n => MeasurableSet.iInter fun h => IsClosed.measurableSet ?_
  exact isClosed_iInter fun y => isClosed_iInter fun _ => isClosed_eq
    (continuous_restricted _ continuous_const continuous_id continuous_const)
    (continuous_restricted _ continuous_const continuous_id continuous_const)

def current (τ : Time) (p₁ : Pair) (y : ℝ) : ℝ := ⨆ m : ℕ, restricted m τ p₁ y

@[fun_prop]
theorem measurable_current (τ : Time) (y : ℝ) :
    Measurable (fun p₁ => current τ p₁ y) :=
  Measurable.iSup fun _ =>
    (continuous_restricted _ continuous_const continuous_id continuous_const).measurable

theorem localized.stable (hl : localized τ p₁) (N : ℕ) :
    ∃ m : ℕ, ∀ n : ℕ, m ≤ n → ∀ y : ℝ, |y| ≤ N →
      restricted n τ p₁ y = current τ p₁ y := by
  obtain ⟨m,hm⟩ := hl N
  refine ⟨m,fun n hn y hy => ?_⟩
  rw [hm _ hn _ hy,current]
  symm
  refine IsGreatest.csSup_eq ⟨⟨m,rfl⟩,?_⟩
  rintro _ ⟨k,rfl⟩
  rcases le_total k m with h|h
  · exact restricted_mono h τ p₁ y
  exact (hm k h y hy).le

theorem localized.continuous (hl : localized τ p₁) :
    Continuous (current τ p₁) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  obtain ⟨N,hN⟩ := exists_nat_gt |y|
  obtain ⟨m,hm⟩ := hl.stable N
  apply (continuous_restricted m (continuous_const (y := τ))
    (continuous_const (y := p₁)) continuous_id).continuousAt.congr
  filter_upwards [continuous_abs.continuousAt (gt_mem_nhds hN)] with x hx
  exact hm m le_rfl x (le_of_lt hx)

open Classical in
def evolve (τ : Time) (p₁ : Pair) : Line :=
  if hl : localized τ p₁ then ⟨current τ p₁,hl.continuous⟩ else 0

@[fun_prop]
theorem measurable_evolve (τ : Time) : Measurable (evolve τ) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro y
  classical
  have he : (fun p₁ => evolve τ p₁ y) = fun p₁ => if localized τ p₁ then current τ p₁ y else 0 := by
    funext p₁
    by_cases h : localized τ p₁ <;> simp [evolve,h]
  rw [he]
  exact Measurable.ite (measurable_localized _) (measurable_current _ _) measurable_const

theorem localized.evolve_eq (hl : localized τ p₁) (y : ℝ) :
    evolve τ p₁ y = current τ p₁ y := by simp [evolve,hl]

theorem localized.windows (hl : localized τ p₁) (y : ℝ) :
    ∀ᶠ m : ℕ in atTop, restricted m τ p₁ y = evolve τ p₁ y := by
  obtain ⟨N,hN⟩ := exists_nat_ge |y|
  obtain ⟨m,hm⟩ := hl.stable N
  filter_upwards [eventually_ge_atTop m] with n hn
  exact (hm n hn y hN).trans (hl.evolve_eq y).symm

theorem localized.maximizes (hl : localized τ p₁) (y : ℝ) :
    IsGreatest (range (offer τ p₁ y)) (evolve τ p₁ y) := by
  constructor
  · obtain ⟨m,hm⟩ := (hl.windows y).exists
    obtain ⟨x,_,he⟩ := (restricted_max m τ p₁ y).1
    exact ⟨x,he.trans hm⟩
  rintro _ ⟨x,rfl⟩
  obtain ⟨m,hm,hx⟩ := ((hl.windows y).and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop |x|)).exists
  exact (le_restricted τ p₁ y hx).trans_eq hm

end
end KPZ.Profiles
