module

public import KPZ.Gain.Counts
public import KPZ.Range.CellPartition

@[expose] public section

namespace KPZ.Gain

open MeasureTheory ProbabilityTheory Filter Real
open Response Response.Coordinates
open scoped ENNReal NNReal
noncomputable section

variable {n N M : ℕ} {K : Type} {s : ℝ≥0}

open Range Fields Calibration Barrier
open CurvatureVariance.Infra.Entropy

variable {L T : ℕ} {P : Partition s K} {u δ α : ℝ}
open MarkedRows
open scoped BigOperators
variable {C : ℝ} {i : Fin n} {k : K}

def Rare (ε δ : ℝ) : Prop :=
  ∀ (s : ℝ≥0) (n : ℕ) (E : ℤ → Set Slice), (∀ z, MeasurableSet (E z)) →
    (∀ z, (clocks s).real (E z) ≤ δ) →
    ∃ Z : Sample n → ℝ, Integrable Z (grid s n) ∧ (∫ ω, Z ω ∂grid s n) ≤ ε*n ∧
      ∀ᵐ ω ∂grid s n, ∀ z : ℕ → ℤ, z 0 = 0 →
        (∑ i : Fin n, (E (z i.val)).indicator (1 : Slice → ℝ) (ω i)) ≤
          Z ω + ε*variation n z

theorem rare {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ Rare ε δ := by
  obtain ⟨δ,hδ,h⟩ := bernoulli hε
  refine ⟨δ,hδ,?_⟩
  intro s n E hm hr
  let V (z : ℤ) := (E z).indicator (1 : Slice → ℝ)
  let Y (i : Fin n) (z : ℤ) (ω : Sample n) := V z (ω i)
  have hv (z : ℤ) : Measurable (V z) := measurable_const.indicator (hm z)
  have hy (i z) : Measurable (Y i z) := (hv z).comp (measurable_pi_apply i)
  have hb (i z ω) : Y i z ω = 0 ∨ Y i z ω = 1 := by
    by_cases he : ω i ∈ E z <;> simp [Y,V,he]
  have ht (i : Fin n) (z : ℤ) : (grid s n).real {ω | Y i z ω = 1} ≤ δ := by
    have he : {ω | Y i z ω = 1} = (fun ω : Sample n => ω i) ⁻¹' (E z) := by
      ext ω
      by_cases hh : ω i ∈ E z <;> simp [Y,V,hh]
    rw [he,(grid_eval s i).measureReal_preimage (hm z).nullMeasurableSet]
    exact hr z
  have hi : iIndepFun (fun i ω z => Y i z ω) (grid s n) :=
    iIndepFun_pi (μ := fun _ : Fin n => clocks s) (X := fun _ ν z => V z ν)
      (fun _ => (measurable_pi_iff.mpr hv).aemeasurable)
  obtain ⟨Z,_,hj,hk,hs⟩ := h (grid s n) Y hy hb ht hi
  exact ⟨Z,hj,hk,hs⟩

end
end KPZ.Gain
