module

public import KPZ.Profiles.Localization

@[expose] public section

namespace KPZ.Drift

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Equilibrium Profiles Comparison.Endpoint Set KPZDirectedLandscape
open scoped Intrinsic

variable {ρ : ProbabilityMeasure Profile} {κ : ℕ → ℕ}
  {ν : FieldLaw} {σ : LineLaw} {A₀ W₀ : Curve} {τ : Time} {f g d : Line}
  {a b c C D K L M p q r u x y z δ ε η : ℝ} {A T : ℝ≥0} {w : Pair}

def addDrift (g : Line) (w : Pair) : Pair := (w.1+g,w.2)

@[fun_prop] theorem continuous_addDrift (g : Line) : Continuous (addDrift g) :=
  (continuous_fst.add continuous_const).prodMk continuous_snd

def gain (τ : Time) (g : Line) (y : ℝ) (w : Pair) :=
  Profiles.evolve τ (addDrift g w) y - (w.1 y + g y)

@[fun_prop] theorem measurable_gain (τ : Time) (g : Line) (y : ℝ) :
    Measurable (gain τ g y) :=
  (((continuous_eval_const y).measurable.comp (measurable_evolve τ)).comp
    (continuous_addDrift g).measurable).sub
    (((continuous_eval_const y).measurable.comp measurable_fst).add measurable_const)

structure Bound (A₀ W₀ : Curve) (C p : ℝ) (τ : Time) (u : ℝ) (w : Pair) (y : ℝ) : Prop where
  stable : localized τ w
  change : |Profiles.evolve τ w y - w.1 y| ≤ C*u^p*A₀ τ
  distance : ∀ x, offer τ w y y ≤ offer τ w y x → |x-y| ≤ C*u^p*W₀ τ
  vertical : |offer τ w y y - w.1 y| ≤ C*u^p*A₀ τ

theorem Bound.optimizer (h : Bound A₀ W₀ C p τ u w y)
    (hx : offer τ w y x = Profiles.evolve τ w y) : |x-y| ≤ C*u^p*W₀ τ :=
  h.distance _ (((h.stable.maximizes y).2 (mem_range_self y)).trans_eq hx.symm)

theorem Bound.restrict (h : Bound A₀ W₀ C p τ u w y) {S : Set ℝ} (hy : y ∈ S) :
    |sSup (offer τ w y '' S) - w.1 y| ≤ C*u^p*A₀ τ := by
  have ht : ∀ z ∈ offer τ w y '' S, z ≤ Profiles.evolve τ w y := by
    rintro z ⟨x,_,rfl⟩
    exact (h.stable.maximizes y).2 (mem_range_self x)
  have hm := mem_image_of_mem (offer τ w y) hy
  exact abs_le.mpr ⟨(abs_le.mp h.vertical).1.trans (sub_le_sub_right
    (le_csSup ⟨_,ht⟩ hm) _),le_trans (sub_le_sub_right
      (csSup_le ⟨_,hm⟩ ht) _) (abs_le.mp h.change).2⟩

end
end KPZ.Drift
