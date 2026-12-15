module

public import KPZ.Unpinned.Operator
public import KPZ.Unpinned.Current

@[expose] public section

namespace KPZ.Unpinned

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift
noncomputable section

variable {σ : LineLaw} {ν : FieldLaw} {τ : Time}
  {w : Pair} {f g : Line} {F : Passage}

open Set

/-- The unpinned stationary measure and the adjoint assertion of Lemma 34.1. -/
theorem reference {W A : ℝ≥0 → ℝ} (h : JointLimit ν W A) (hb : Brownian.Law σ 2) :
    Normalized σ ν ∧ Spatial.OutputBound σ ν ∧
    ∀ τ : Time,
      MeasurePreserving (Profiles.evolve τ) ((law σ).prod (ν : Measure Passage)) (law σ) ∧
      MeasurePreserving (reverse τ) ((law σ).prod (ν : Measure Passage)) (law σ) ∧
      (∀ᵐ w ∂(law σ).prod (ν : Measure Passage), ∀ x,
        IsLeast (range fun y => w.1 y - fieldAt w.2 0 τ.val τ.property x y)
          (reverse τ w x)) ∧
      ∃ P : Space σ →L[ℝ] Space σ, ‖P‖ ≤ 1 ∧ ∀ b : Space σ,
        P b =ᵐ[law σ] (fun f => ∫ F, b (Profiles.evolve τ (f,F)) ∂(ν : Measure Passage)) ∧
        (ContinuousLinearMap.adjoint P) b =ᵐ[law σ]
          (fun f => ∫ F, b (reverse τ (f,F)) ∂(ν : Measure Passage)) := by
  obtain ⟨hn,hs,ha⟩ := ThreeJump.limit_assumptions h hb
  refine ⟨hn,hs,fun τ => ?_⟩
  have hp := preserves hn ha τ
  refine ⟨hp.1,hp.2,reverse_min hn τ,step hp.1,step_norm hp.1,
    fun b => ⟨step_apply hp.1 b,?_⟩⟩
  rw [adjoint hn ha]
  exact step_apply hp.2 b

end
end KPZ.Unpinned
