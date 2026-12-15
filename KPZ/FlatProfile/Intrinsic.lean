module

public import KPZ.FlatProfile.Joint
public import KPZ.Transition.Deposition

@[expose] public section

namespace KPZ.FlatProfile

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
open Profiles Calibration Fields Interpolation Intrinsic Intervals Geodesics KPZDirectedLandscape
noncomputable section

variable {n m : ℕ} {w α R δ : ℝ} {η : Timeline} {P : FieldLaw}
  {W A : ℕ → ℝ} {k : ℕ → ℕ}

open Drift
variable {Q : FieldLaw}

def width (n : ℕ) := (12:ℝ)^(1/6:ℝ)*spatialWidth n

def amplitude (n : ℕ) := cubeScale 12 * beta n

theorem scales : ∃ B, Scales width amplitude B ∧ ∀ᶠ n in atTop, amplitude n ≤ B * beta n := by
  have h := zoom_scales standard_pos
  rw [ell_standard_sq,ell_standard] at h
  exact h

theorem localized_intrinsic (hk : Tendsto k atTop atTop)
    (hp : Tendsto (fun j => PointSource.deposition (k j)) atTop (𝓝 P)) :
    ∀ᵐ F ∂(P : Measure Passage), localized unitTime (0,F) := by
  obtain ⟨B,hs,ha⟩ := scales
  exact localizes hs ha hk hp

theorem joint_intrinsic (hk : Tendsto k atTop atTop)
    (hp : Tendsto (fun j => PointSource.deposition (k j)) atTop (𝓝 P)) :
    TendstoInDistribution (fun j => joint (k j) (width (k j)) (amplitude (k j))) atTop limit
      (fun _ => process) (P : Measure Passage) := by
  obtain ⟨B,hs,_⟩ := scales
  exact joint_limit hs hk hp (localized_intrinsic hk hp)

theorem compactness (hk : Tendsto k atTop atTop) :
    ∃ (φ : ℕ → ℕ) (P : FieldLaw), StrictMono φ ∧ IsDLLaw P ∧
      TendstoInDistribution
        (fun j => joint (k (φ j)) (width (k (φ j))) (amplitude (k (φ j)))) atTop limit
        (fun _ => process) (P : Measure Passage) := by
  obtain ⟨φ,P,hφ,hp,h⟩ := Transition.compactness hk
  exact ⟨φ,P,hφ,h,joint_intrinsic (hk.comp hφ.tendsto_atTop) hp⟩

theorem deposit_limit (hQ : Laws.Limit Q) (ha : Reference.Approximation Q) :
    Tendsto (fun n => profileLaw n (width n) (amplitude n)) atTop
      (𝓝 (Q.map (Transition.output unitTime 0))) := by
  obtain ⟨B,hB,_⟩ := scales
  apply tendsto_of_subseq_tendsto
  intro k hk
  obtain ⟨φ,σ,P,hφ,ht,hp,hq,hs,he⟩ := Transition.subsequence hQ ha hk
  have ha := hk.comp hφ.tendsto_atTop
  have hl := profile_limit hB ha ht (localized_intrinsic ha ht)
  have hm : P.map (Transition.output unitTime 0) = Q.map (Transition.output unitTime 0) :=
    ProbabilityMeasure.toMeasure_injective ((he unitTime).flat hp hq hs).map_eq
  rw [hm] at hl
  exact ⟨φ,hl⟩

theorem distribution {ν : LineLaw} (hl : Tendsto (fun n => profileLaw n (W n) (A n))
    atTop (𝓝 ν)) :
    TendstoInDistribution (fun n => profile n (W n) (A n)) atTop id
      (fun n => clocks n) (ν : Measure Line) := by
  refine ⟨fun _ => (measurable_profile _ _ _).aemeasurable,measurable_id.aemeasurable,?_⟩
  change Tendsto _ atTop (𝓝 (ν.map id))
  rw [show ν.map id = ν by apply ProbabilityMeasure.toMeasure_injective; exact Measure.map_id]
  exact hl

theorem intrinsic (hQ : Laws.Limit Q) (ha : Reference.Approximation Q) :
    TendstoInDistribution (fun n => profile n (width n) (amplitude n)) atTop
      (Transition.output unitTime 0) (fun n => clocks n) (Q : Measure Passage) :=
  ⟨fun _ => (measurable_profile _ _ _).aemeasurable,(Transition.measurable_output _ _).aemeasurable,
    deposit_limit hQ ha⟩

end

end KPZ.FlatProfile
