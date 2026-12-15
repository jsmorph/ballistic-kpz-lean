module

public import KPZ.Jump.Force.Location
public import KPZ.Jump.Force.Count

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
open Response (NormBound)

namespace Force

variable {ρ : ProbabilityMeasure ℝ}

theorem averaged_chance (h : Normalized σ ν) (hC : 0 < C)
    (hc : ∀ x y : ℝ, x ≤ y → (ρ : Measure ℝ).real (Icc x y) ≤ C*(y-x))
    (hb : ∀ᵐ W ∂(ρ : Measure ℝ), |W| ≤ C) :
    ∀ᶠ u : ℝ in atTop, ∀ τ : Time, ∀ R M z x : ℝ,
      Except (σ.prod ν : Measure Pair) (1/u^70) (Winner τ R) →
      |z|+C+R ≤ M → avgChance σ ν ρ M (10*fluct u) x τ z ≤ 1/u^68 := by
  filter_upwards [force_cost h.brownian ν 70,eventually_ge_atTop (2*C+2)] with
    u hf hu τ R M z x he hM
  have hp : 0 < u := by linarith
  have hδ := fluct_pos hp
  have hm : Measurable (fun W : ℝ => z+W) := by fun_prop
  have hi := ((chance_test σ ν M (10*fluct u) x τ).comp hm).integrable (ρ : Measure ℝ)
  have hj := ((probability_test σ ν M (fluct u) x τ).comp hm).integrable (ρ : Measure ℝ)
  refine le_trans (integral_mono hi ((hj.const_mul u).add (integrable_const (1/u^70)))
    (fun W => hf M _ x hδ τ (z+W))) ?_
  simp only [Pi.add_apply]
  rw [integral_add (hj.const_mul _) (integrable_const _),integral_const_mul,
    integral_const,probReal_univ,one_smul]
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (averaged_location h hδ he hM x hC.le hc hb) hp.le) le_rfl).trans ?_
  rw [fluct]
  field_simp
  nlinarith

end Force

end
end KPZ.Jump
