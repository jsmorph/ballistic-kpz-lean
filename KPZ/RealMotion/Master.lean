module

public import KPZ.RealMotion.Closure
public import KPZ.Range.Theorem

@[expose] public section

namespace KPZ.RealMotion

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Intervals Calibration Fields Comparison.Endpoint Comparison.Shape Comparison.Motion

variable {a b c d e u v r z x y q p ε η δ A B M D H C R : ℝ} {t h n : ℝ≥0}
  {i j k o : ℤ} {ω : Slice} {ρ : Timeline} {S : Set ℝ}

theorem master_all (hq : Cone q) (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ C p : ℝ, 1 ≤ C ∧ 1 ≤ p ∧ ∀ n : ℝ≥0, 1 ≤ n → ∀ r : ℝ, 1 ≤ r →
      Except process (C*exp (-r)) (fun ρ => Master q ε C p Set.univ n r (slab n ρ)) := by
  obtain ⟨v,η,M,hm⟩ := margins Range.estimates.window hq he he'
  obtain ⟨C,p,hC,hp,h₀⟩ := master Range.estimates hm.larger hm.tol hm.small
  refine ⟨constant C p,p,hC.trans (constant_ge hC p),hp,fun n hn r hr => ?_⟩
  apply ((h₀ (cuts n) (countable_cuts n) n hn r hr).mono
    (mul_le_mul_of_nonneg_right (constant_ge hC p) (exp_pos _).le)).eventually
  filter_upwards [sampled n] with ρ hρ h
  exact hρ.extend hm hC hp hn hr h

end
end KPZ.RealMotion
