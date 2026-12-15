module

public import KPZ.Drift.Cameron
public import KPZ.Drift.Linear
public import KPZ.Profiles.Invariant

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

def Shift (σ : LineLaw) (g : Line) (F : Line → ℝ) : Prop :=
  Measurable F ∧ ∀ (ν : FieldLaw) {G : Pair → ℝ}, Measurable G →
    (∫ w, G (addDrift g w) ∂(σ.prod ν : Measure Pair)) =
      ∫ w, exp (F w.1) * G w ∂(σ.prod ν : Measure Pair)

variable {F H : Line → ℝ}

theorem Shift.zero (σ : LineLaw) : Shift σ 0 (fun _ => 0) :=
  ⟨measurable_const,fun _ _ _ => by simp [addDrift]⟩

theorem Shift.interval (h : Brownian.Law σ V) (hV : 0 < V) (hab : a < b) (p : ℝ) :
    Shift σ (Drift.segment a b p) (fun f => p/V * Drift.gap a b f - p^2*(b-a)/(2*V)) :=
  ⟨(measurable_const.mul (Drift.continuous_gap a b).measurable).sub measurable_const,
    fun ν _ hg => cameron_integral h hV hab p ν hg⟩

theorem Shift.add (hg : Shift σ g F) (hd : Shift σ d H) :
    Shift σ (g+d) (fun f => F (f-d) + H f) := by
  have hm := hg.1.comp (measurable_id.sub (measurable_const (a := d)))
  refine ⟨hm.add hd.1,fun ν G hG => ?_⟩
  have he := hg.2 ν (hG.comp (continuous_addDrift d).measurable)
  have hh := hd.2 ν ((hm.comp measurable_fst).exp.mul hG)
  simp only [Function.comp_apply,Pi.mul_apply,Pi.sub_apply,id_eq,addDrift,
    add_sub_cancel_right] at he hh
  simp only [addDrift,← add_assoc,exp_add]
  rw [he,hh]
  apply integral_congr_ae
  filter_upwards with w
  ring

def ratio (τ : Time) (g : Line) (F : Line → ℝ) (w : Pair) :=
  F (update τ (addDrift g w)) - F (w.1+g)

theorem Shift.measurable_ratio (hg : Shift σ g F) (τ : Time) :
    Measurable (ratio τ g F) :=
  (hg.1.comp ((measurable_update τ).comp (continuous_addDrift g).measurable)).sub
    (hg.1.comp (measurable_fst.add measurable_const))

theorem Shift.change (hg : Shift σ g F)
    (hi : MeasurePreserving (update τ) (σ.prod ν : Measure Pair) σ)
    {G : Line → ℝ} (hG : Measurable G) :
    (∫ w, exp (ratio τ g F w) * G (update τ (addDrift g w)) ∂(σ.prod ν : Measure Pair)) =
      ∫ w, G (w.1+g) ∂(σ.prod ν : Measure Pair) := by
  have h₁ := hg.2 ν (((hg.1.comp hi.measurable).sub
    (hg.1.comp measurable_fst)).exp.mul (hG.comp hi.measurable))
  have h₂ := hg.2 ν (hG.comp measurable_fst)
  have hf : MeasurePreserving Prod.fst (σ.prod ν : Measure Pair) σ :=
    measurePreserving_fst
  have m₁ := integral_map (μ := (σ.prod ν : Measure Pair)) hi.measurable.aemeasurable (hg.1.exp.mul hG).aestronglyMeasurable
  have m₂ := integral_map (μ := (σ.prod ν : Measure Pair)) hf.measurable.aemeasurable (hg.1.exp.mul hG).aestronglyMeasurable
  rw [hi.map_eq] at m₁
  rw [hf.map_eq] at m₂
  refine h₁.trans (Eq.trans ?_ (m₁.symm.trans (m₂.trans h₂.symm)))
  apply integral_congr_ae
  filter_upwards with w
  simp only [Function.comp_apply,Pi.mul_apply,Pi.sub_apply,← mul_assoc,← exp_add]
  rw [add_comm (F w.1),sub_add_cancel]

theorem Shift.mass (hg : Shift σ g F)
    (hi : MeasurePreserving (update τ) (σ.prod ν : Measure Pair) σ) :
    (∫ w, exp (ratio τ g F w) ∂(σ.prod ν : Measure Pair)) = 1 := by
  simpa using hg.change hi (measurable_const (a := (1:ℝ)))

end
end KPZ.TiltLaw
