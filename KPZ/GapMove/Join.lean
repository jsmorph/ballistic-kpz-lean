module

public import KPZ.GapMove.Current

@[expose] public section

namespace KPZ.GapMove

open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Set Jump Comparison.Endpoint

variable {ν P Q : FieldLaw} {σ : LineLaw} {τ : Time}
  {a b c d e l p q r s t u v x y z g δ ε M B C : ℝ} {i j k L N : ℕ}

/-- Conditional input given the left input and right output of the Q transition. -/
abbrev Input (σ : LineLaw) (Q : FieldLaw) (τ : Time) (M g z : ℝ) :=
  Fill (source σ Q τ (-2*M)) (cut (-2*M) z (z+g) (2*M)) Prod.fst

theorem input_exists (σ : LineLaw) (Q : FieldLaw) (τ : Time) (M g z : ℝ) :
    Nonempty (Input σ Q τ M g z) :=
  fill _ (measurable_cut _ _ _ _) measurable_fst

/-- The P pair supplies the observed data and the full output.
The conditional input uses an independent uniform draw. -/
def law (P : FieldLaw) (G : Input σ Q τ M g z) : Measure Duo :=
  ((source σ P τ (-2*M)).prod (volume : Measure unitInterval)).map
    (mix G.fn (cut (-2*M) z (z+g) (2*M)))

instance (P : FieldLaw) (G : Input σ Q τ M g z) : IsProbabilityMeasure (law P G) :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_mix G.measurable (measurable_cut _ _ _ _)).aemeasurable).mpr inferInstance

structure Estimate (σ : LineLaw) (P Q : FieldLaw) (τ : Time) (M g ε : ℝ) : Prop where
  move : ∀ z ∈ positions M g, z+g ∈ positions M g →
    ∀ (G : Input σ Q τ M g z) (G' : Input σ Q τ M g (z+g)),
      Marginal (law P G) (law P G') (Icc (-M) M) (outside M g z) ε ∧
      Marginal (law P G) (law P G') (outside M g z) (Icc (-M) M) ε
  initial : ∀ z ∈ Icc (-M-7*g) (-M-5*g), ∀ G : Input σ Q τ M g z,
    Marginal (law P G) (source σ Q τ (-2*M)) (Icc (-M) M) (Icc (-M) M) ε
  final : ∀ z ∈ Icc (M+5*g) (M+7*g), ∀ G : Input σ Q τ M g z,
    Marginal (law P G) (source σ P τ (-2*M)) (Icc (-M) M) (Icc (-M) M) ε
  close : ∀ z ∈ positions M g, ∀ G : Input σ Q τ M g z,
    Except (law P G) ε (Tracks (-M) M (3 * tolerance τ g))

theorem position (hM : 2 ≤ M) (hz : z ∈ positions M g) :
    z ∈ positions (2*M-2) g :=
  ⟨by linarith only [hM,hz.1],by linarith only [hM,hz.2]⟩

theorem reframe (hr : Ready σ P Q τ (2*M-2) g d ε) (hM : 2 ≤ M)
    (hz : z ∈ positions M g) (G : Input σ Q τ M g z) :
    ∃ Γ : Frame σ P Q τ (2*M-2) g ε z, Γ.law = law P G := by
  obtain ⟨Γ⟩ := hr.frame z (position hM hz)
  unfold Frame base at Γ ⊢
  rw [show -(2*M-2)-2 = -2*M by ring,show 2*M-2+2 = 2*M by ring] at Γ ⊢
  exact ⟨{Γ with left := G},rfl⟩

theorem move (hr : Ready σ P Q τ (2*M-2) g d ε) (hM : 2 ≤ M)
    (hz : z ∈ positions M g) (hz' : z+g ∈ positions M g)
    (G : Input σ Q τ M g z) (G' : Input σ Q τ M g (z+g)) (he : 6*ε ≤ δ) :
    Marginal (law P G) (law P G') (Icc (-M) M) (outside M g z) δ ∧
    Marginal (law P G) (law P G') (outside M g z) (Icc (-M) M) δ := by
  obtain ⟨Γ,r⟩ := reframe hr hM hz G
  obtain ⟨Γ',r'⟩ := reframe hr hM hz' G'
  have hext : outside M g z ⊆ outside (2*M-2) g z :=
    inter_subset_inter (Icc_subset_Icc (by linarith) (by linarith)) Subset.rfl
  rw [← r,← r']
  have hh := hr.move (position hM hz) Γ Γ'
  exact ⟨hh.1.mono (subset_univ _) hext he,hh.2.mono hext (subset_univ _) he⟩

end
end KPZ.GapMove
