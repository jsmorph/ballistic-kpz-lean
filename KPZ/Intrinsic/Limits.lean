module

public import KPZ.Centered.Theorem
public import KPZ.Geodesics.Theorem
public import KPZ.Intrinsic.Theorem
public import KPZ.Fields.Relative

@[expose] public section

namespace KPZ

open MeasureTheory Filter Set Topology Fields Calibration
open KPZDirectedLandscape KPZDirectedLandscape.FieldProbability
open scoped ENNReal NNReal
noncomputable section

theorem Fields.local_passage {q : ℝ} (hq : q < 1) : LocalKernel q :=
  local_of_growth angular_contraction Centered.tail beta_growth hq

theorem Fields.relative_passage {ε q : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (hq : q < 1) :
    RelativeLocal ε q :=
  relative_of_growth angular_contraction Centered.tail beta_growth hε hε' hq

theorem Comparison.Endpoint.estimates : Comparison.Endpoint.Hypotheses :=
  ⟨angular_contraction,Centered.tail,beta_growth,superlinear_loss⟩

namespace Intrinsic

variable {W A : ℕ → ℝ} {B : ℝ} {ν : FieldLaw} {m : ℕ → ℕ}

theorem pressure_tight :
    IsTightMeasureSet (range fun n =>
      (law n (spatialWidth n) (beta n) : Measure Passage)) :=
  tight Centered.tail

theorem compact_moments {K : Set R4up} {p : ℝ} (hk : IsCompact K) (hp : 0 < p) :
    ∃ L : ℝ≥0∞, L ≠ ∞ ∧ ∀ n,
      (∫⁻ f, supPower K p f ∂(law n (spatialWidth n) (beta n) : Measure Passage)) ≤ L :=
  pressure_scales.supremum Centered.tail hk hp

theorem limits (h : Geodesics.Scales W A B) (hm : Tendsto m atTop atTop) :
    ∃ (ν : FieldLaw) (k : ℕ → ℕ), StrictMono k ∧
      Tendsto (fun j => law (m (k j)) (W (m (k j))) (A (m (k j)))) atTop (𝓝 ν) ∧
      (∀ᵐ F ∂(ν : Measure Passage), Geodesics.Geometry F) ∧ metric_composition ν ∧
      ∀ K : Set R4up, IsCompact K → ∀ p : ℝ, 0 < p →
        (∫⁻ f, supPower K p f ∂(ν : Measure Passage)) ≠ ∞ := by
  have hs : Scaled W A := ⟨B,h.factor,h.eventually.mono fun _ h₁ => h₁.1⟩
  have ht := (hs.tight Centered.tail).subset (Set.range_comp_subset_range m _)
  obtain ⟨ν,k,hk,hν⟩ := exists_subseq_tendsto_of_tight (fun j => law (m j) (W (m j)) (A (m j))) ht
  have h' := Geodesics.geometry Centered.tail h (hm.comp hk.tendsto_atTop) hν
  exact ⟨ν,k,hk,hν,h',Geodesics.composition_of_geometry h',
    fun _ hK _ hp => hs.limit_supremum Centered.tail hK hp (k := m ∘ k) hν⟩

theorem pressure_limits (hm : Tendsto m atTop atTop) :
    ∃ (ν : FieldLaw) (k : ℕ → ℕ), StrictMono k ∧
      Tendsto (fun j => law (m (k j)) (spatialWidth (m (k j))) (beta (m (k j)))) atTop (𝓝 ν) ∧
      (∀ᵐ F ∂(ν : Measure Passage), Geodesics.Geometry F) ∧ metric_composition ν ∧
      ∀ K : Set R4up, IsCompact K → ∀ p : ℝ, 0 < p →
        (∫⁻ f, supPower K p f ∂(ν : Measure Passage)) ≠ ∞ :=
  by
    exact limits (m := m) (W := fun n => spatialWidth n) (A := fun n => beta n)
      Geodesics.pressure hm

end Intrinsic

end
end KPZ
