module

public import KPZ.Jump.Clip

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

def densityCost := exp 3 * exp 1 + 1 * exp 1

theorem densityCost_pos : 0 < densityCost := by unfold densityCost; positivity

/-- The two weights have bounded second moments under the zero-drift law.
On the event that clipping has no effect, the output weight equals the
product of the input density and the three currents' exponential. -/
theorem clipped_change (h : Normalized σ ν) (hab : a < b) (hbc : b < c)
    (h₁ : b-a ≤ 1) (h₂ : c-b ≤ 1) (hp : |p| ≤ 1) (hq : |q| ≤ 1)
    (hδ : 0 ≤ δ) (he : Except (σ.prod ν : Measure Pair) (δ^2) (Unclipped τ a b c))
    {G : Line → ℝ} (hG : Test 1 G) :
    |(∫ w, triple τ a b c p q (addDrift (slope a b c p q) w) *
        G (Profiles.update τ (addDrift (slope a b c p q) w)) ∂(σ.prod ν : Measure Pair)) -
      ∫ f, G (f+slope a b c p q) ∂(σ : Measure Line)| ≤ densityCost * δ := by
  have ht := triple_test τ a b c hp hq
  have hi := invariant h τ
  have hs := shift h.brownian hab hbc p q
  have hn := density_norm h.brownian ν hab hbc h₁ h₂ hp hq
  have hf : MeasurePreserving Prod.fst (σ.prod ν : Measure Pair) σ := measurePreserving_fst
  let K w := triple τ a b c p q w * G (Profiles.update τ w)
  have hk : Test (exp 3) K := by
    refine ⟨ht.measurable.mul (hG.measurable.comp hi.measurable),fun w => ?_⟩
    rw [show K w = _ from rfl,abs_mul]
    simpa using mul_le_mul (ht.bound w) (hG.bound (Profiles.update τ w)) (abs_nonneg _) (exp_pos _).le
  have h₃ := norm_weight (hn.comp hf) hk (exp_pos _).le
  have h₄ := (norm_weight hn hG zero_le_one).comp hi
  have hb := rare h₃ h₄ hδ he (fun w hw => by
    change exp (energy a b c p q w.1) * (triple τ a b c p q w * G _) =
      exp (energy a b c p q (Profiles.update τ w)) * G _
    rw [← mul_assoc,exact_change hw])
  have ha := hs.2 ν hk.measurable
  let Z f := exp (energy a b c p q f) * G f
  have hZ : Measurable Z := (continuous_energy _ _ _ _ _).measurable.exp.mul hG.measurable
  have h₅ := hs.2 ν (hG.measurable.comp hf.measurable)
  have h₆ := mean_map hf ((hG.measurable).comp
    (measurable_id.add (measurable_const (a := slope a b c p q))))
  have h₇ : (∫ f, G (f+slope a b c p q) ∂(σ : Measure Line)) =
      ∫ w, Z (Profiles.update τ w) ∂(σ.prod ν : Measure Pair) :=
    h₆.symm.trans (h₅.trans ((mean_map hf hZ).trans (mean_map hi hZ).symm))
  change |(∫ w, K (addDrift (slope a b c p q) w) ∂(σ.prod ν : Measure Pair)) - _| ≤ _
  rw [ha,h₇]
  exact hb

theorem clipped_mass (h : Normalized σ ν) (hab : a < b) (hbc : b < c)
    (h₁ : b-a ≤ 1) (h₂ : c-b ≤ 1) (hp : |p| ≤ 1) (hq : |q| ≤ 1)
    (hδ : 0 ≤ δ) (he : Except (σ.prod ν : Measure Pair) (δ^2) (Unclipped τ a b c)) :
    |(∫ w, triple τ a b c p q (addDrift (slope a b c p q) w) ∂(σ.prod ν : Measure Pair)) - 1| ≤
      densityCost * δ := by
  have hG : Test 1 (fun _ : Line => 1) := ⟨measurable_const,by simp⟩
  simpa using clipped_change h hab hbc h₁ h₂ hp hq hδ he hG

end
end KPZ.Jump
