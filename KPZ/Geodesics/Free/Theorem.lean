module

public import KPZ.Geodesics.Free.Moments

@[expose] public section

namespace KPZ.Geodesics

open MeasureTheory Filter Set Topology
open KPZDirectedLandscape
open scoped NNReal ENNReal
noncomputable section

namespace Free

open Real Intrinsic Intervals Calibration Fields
open Comparison Comparison.Endpoint Comparison.Shape Comparison.Motion

variable {W A : ℕ → ℝ} {k l : ℕ → ℕ} {ν : FieldLaw} {F : Passage}
  {D B C p G M R L r x y z s t u a b c d : ℝ} {N T J : ℝ≥0}
  {i j m o : ℤ} {n : ℕ} {ρ : Timeline}

structure Convergence (k : ℕ → ℕ) (X : ℕ → Slice → ℝ) (ν : FieldLaw) : Prop where
  growth : ∃ η : ℝ, 0 < η ∧ ∀ᵐ F ∂(ν : Measure Passage), Coercive η F
  attained : ∀ᵐ F ∂(ν : Measure Passage), IsGreatest (range (terminal F)) (maximum F)
  distribution : TendstoInDistribution X atTop maximum (fun j => clocks (k j)) (ν : Measure Passage)
  finite : ∀ m : ℕ, Integrable (fun F => maximum F ^m) (ν : Measure Passage)
  moments : ∀ m : ℕ, Tendsto (fun j => ∫ ω, X j ω ^m ∂clocks (k j))
    atTop (𝓝 (∫ F, maximum F ^m ∂(ν : Measure Passage)))

theorem convergence (hc : Fields.CenteredTail) (hs : Scales W A B)
    (ha : ∀ᶠ n in atTop, A n ≤ B*beta n)
    (hk : Tendsto k atTop atTop)
    (hf : Tendsto (fun j => law (k j) (W (k j)) (A (k j))) atTop (𝓝 ν)) :
    Convergence k (fun j => flat (k j) (A (k j))) ν := by
  have hh : Hypotheses := ⟨angular_contraction,hc,beta_growth,superlinear_loss⟩
  have hw := weak hc hs ha hk hf
  have hm := moments hh hs hk hw
  obtain ⟨η,hη,he⟩ := coercive hc hs ha hk hf
  exact ⟨⟨η,hη,he⟩,he.mono fun _ h => h.maximum hη,hw,fun m => (hm m).1,fun m => (hm m).2⟩

/-- The flat-height limit and convergence of all moments in Theorem 19.4. -/
theorem pressure_flat (hc : Fields.CenteredTail) (hk : StrictMono k)
    (hf : Tendsto (fun j => law (k j) (spatialWidth (k j)) (beta (k j))) atTop (𝓝 ν)) :
    Convergence k (fun j => fluctuation beta (k j)) ν := by
  have h := convergence hc pressure (Eventually.of_forall fun _ => by simp) hk.tendsto_atTop hf
  rwa [show (fun j => fluctuation beta (k j)) = (fun j => flat (k j) (beta (k j))) by
    funext j ω
    simp only [flat,fluctuation,NNReal.coe_natCast]]

end Free

end
end KPZ.Geodesics
