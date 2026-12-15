module

public import KPZ.TiltLaw.Ramp
public import KPZ.Drift.Moments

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

def candidate (τ : Time) (g : Line) (y : ℝ) (w : Pair) (x : ℝ) :=
  offer τ (addDrift g w) y x - (w.1 y+g y)

theorem best (h : localized τ (addDrift g w)) (y : ℝ) :
    IsGreatest (Set.range (candidate τ g y w)) (gain τ g y w) := by
  obtain ⟨⟨x,hx⟩,ht⟩ := h.maximizes y
  refine ⟨⟨x,by rw [candidate,hx,gain]⟩,?_⟩
  rintro z ⟨x,rfl⟩
  exact sub_le_sub_right (ht (Set.mem_range_self x)) _

def move (y : ℝ) : Pair → Pair := Prod.map (recenter y) (shiftField y 0)

theorem move_preserving (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν) (y : ℝ) :
    MeasurePreserving (move y) (σ.prod ν : Measure Pair) (σ.prod ν) :=
  (increments hρ hl y).prod (hl.field.translations y 0)

theorem translate_candidate (τ : Time) (p y : ℝ) (w : Pair) (x : ℝ) :
    candidate τ (linearDrift p) 0 (move y w) x =
      candidate τ (linearDrift p) y w (x+y) := by
  simp [candidate,offer,move,recenter,addDrift,shiftField,fieldAt]
  ring

theorem gain_translate (h : localized τ (addDrift (linearDrift p) w))
    (ht : localized τ (addDrift (linearDrift p) (move y w))) :
    gain τ (linearDrift p) y w = gain τ (linearDrift p) 0 (move y w) := by
  apply (best h y).unique
  have hh : Set.range (candidate τ (linearDrift p) y w) =
      Set.range (candidate τ (linearDrift p) 0 (move y w)) := by
    ext a
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x-y,by rw [translate_candidate,sub_add_cancel]⟩
    rintro ⟨x,rfl⟩
    exact ⟨x+y,(translate_candidate _ _ _ _ _).symm⟩
  rw [hh]
  exact best ht _

theorem gain_mean (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν)
    (τ : Time) (p y : ℝ) :
    (∫ w, gain τ (linearDrift p) y w ∂(σ.prod ν : Measure Pair)) =
      ∫ w, gain τ (linearDrift p) 0 w ∂(σ.prod ν : Measure Pair) := by
  have hm := move_preserving hρ hl y
  have he := integral_map (μ := (σ.prod ν : Measure Pair)) hm.measurable.aemeasurable
    (measurable_gain τ (linearDrift p) 0).aestronglyMeasurable
  rw [hm.map_eq] at he
  refine (integral_congr_ae ?_).trans he.symm
  have hp := linearDrift_lipschitz (Real.le_coe_toNNReal |p|)
  have ho := Drift.optimized hρ hl
  filter_upwards [ho,hm.quasiMeasurePreserving.ae ho] with w hw ht
  exact gain_translate (hw τ _ hp) (ht τ _ hp)

end
end KPZ.TiltLaw
