module

public import KPZ.TiltLaw.Slice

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

def restart (α β : Time) (p : ℝ) (w : Pair) : Pair :=
  (advance α p w, remaining α β w.2)

theorem restart_law (hl : Converges ρ κ A₀ W₀ σ ν)
    (hi : MeasurePreserving (advance α p) (σ.prod ν : Measure Pair) σ) (β : Time) :
    IdentDistrib (frame β) (restart α β p) (σ.prod ν : Measure Pair) (σ.prod ν) := by
  have hr : Measurable (fun w : Pair => remaining α β w.2) :=
    (measurable_slice _).comp measurable_snd
  refine ⟨(measurable_frame _).aemeasurable,(hi.measurable.prodMk hr).aemeasurable,?_⟩
  have hs : MeasurePreserving Prod.snd (σ.prod ν : Measure Pair) ν := measurePreserving_snd
  have hm : (σ.prod ν : Measure Pair).map (fun w => remaining α β w.2) =
      (ν : Measure Passage).map (slice 0 β.val β.property) := by
    rw [remaining_eq]
    have hh := (hl.field.translations 0 α.val).comp hs
    exact ((Measure.map_map (measurable_slice _) hh.measurable).symm.trans
      (congrArg (Measure.map _) hh.map_eq))
  unfold restart
  rw [(next_independent hl.field.slabs σ α β p).map_prod_eq_prod_map_map
    hi.measurable.aemeasurable hr.aemeasurable,hi.map_eq,hm,ProbabilityMeasure.toMeasure_prod,
    frame,← Measure.map_prod_map _ _ measurable_id (measurable_slice _),Measure.map_id]

theorem restart_localized (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν)
    (hi : MeasurePreserving (advance α p) (σ.prod ν : Measure Pair) σ) (β : Time) :
    ∀ᵐ w ∂(σ.prod ν : Measure Pair), localized β (addDrift (linearDrift p) (restart α β p w)) := by
  apply ((restart_law hl hi β).comp (continuous_addDrift (linearDrift p)).measurable).ae_snd
    (p := localized β) (measurable_localized β)
  filter_upwards [Drift.optimized hρ hl] with w hw
  exact hw β _ (linearDrift_lipschitz (Real.le_coe_toNNReal _))

theorem offer_later (α β : Time) (p : ℝ) (w : Pair) (x y : ℝ) :
    offer β (addDrift (linearDrift p) (restart α β p w)) y x =
    Profiles.evolve α (addDrift (linearDrift p) w) x -
      Profiles.evolve α (addDrift (linearDrift p) w) 0 +
      fieldAt w.2 α.val (more α β).val (later α β) x y := by
  simp [offer,addDrift,restart,advance,output,remaining,slice,atTimes,fieldAt]

theorem composed (h : Geodesics.Geometry w.2)
    (h₁ : localized α (addDrift (linearDrift p) w))
    (h₂ : localized β (addDrift (linearDrift p) (restart α β p w)))
    (h₃ : localized (more α β) (addDrift (linearDrift p) w)) (y : ℝ) :
    Profiles.evolve (more α β) (addDrift (linearDrift p) w) y =
      Profiles.evolve α (addDrift (linearDrift p) w) 0 +
      Profiles.evolve β (addDrift (linearDrift p) (restart α β p w)) y := by
  have hm (x : ℝ) := h.composition 0 α.val (more α β).val α.property (later α β) x y
  apply le_antisymm
  · obtain ⟨x,hx⟩ := ((h₃.maximizes y).1)
    obtain ⟨z,hz⟩ := (hm x).1
    have ha := (h₁.maximizes z).2 (Set.mem_range_self x)
    have hb := (h₂.maximizes y).2 (Set.mem_range_self z)
    rw [offer_later] at hb
    simp only [offer,addDrift] at hx ha hb ⊢
    linarith only [hx,hz,ha,hb]
  obtain ⟨z,hz⟩ := (h₂.maximizes y).1
  obtain ⟨x,hx⟩ := (h₁.maximizes z).1
  have ha := (hm x).2 (Set.mem_range_self z)
  have hb := (h₃.maximizes y).2 (Set.mem_range_self x)
  rw [offer_later] at hz
  simp only [offer,addDrift] at hz hx hb ⊢
  linarith only [hx,hz,ha,hb]

theorem gain_add (h : Geodesics.Geometry w.2)
    (h₁ : localized α (addDrift (linearDrift p) w))
    (h₂ : localized β (addDrift (linearDrift p) (restart α β p w)))
    (h₃ : localized (more α β) (addDrift (linearDrift p) w)) :
    gain (more α β) (linearDrift p) 0 w = gain α (linearDrift p) 0 w +
      gain β (linearDrift p) 0 (restart α β p w) := by
  unfold gain
  rw [composed h h₁ h₂ h₃]
  simp [restart,advance,output,sub_add_eq_add_sub]

end
end KPZ.TiltLaw
