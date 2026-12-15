module

public import KPZ.EnvelopeBoxes.Supremum
public import KPZ.EnvelopeBoxes.Rapid
public import KPZ.Response.Unfavorable.Interpolated

@[expose] public section

namespace KPZ.EnvelopeBoxes

open MeasureTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Barrier PressureBlocks BoxBounds Intervals
noncomputable section

variable {t : ℝ≥0} {m D u s a : ℝ} {x y : ℤ}

open Fields.Contact

variable {α : ℝ}

theorem admissible (hα : 0 ≤ α) (hα' : α ≤ 1) (ht : 1 ≤ t) :
    Admissible t (realScale α t) := by
  let j := Nat.log 2 ⌊(t:ℝ)⌋₊
  obtain ⟨_,hu,hl,_⟩ := bracket_scale hα ht
  exact ⟨ht,(amplitude_one α j).trans hl,
    (beta_mono (zero_lt_one.trans_le ht) hu).trans
      ((beta_le_amplitude α (j+1)).trans ((slow_growth hα' j).trans (by gcongr)))⟩

/-- Box estimates for the interpolated dyadic envelope. -/
structure Estimates (α : ℝ) : Prop where
  point : ∃ C : ℝ, 1 ≤ C ∧ ∀ {t : ℝ≥0} {s : ℝ}, 1 ≤ t → 0 ≤ s →
    ∀ x y : ℤ, |(y:ℝ)-x| ≤ realSpan α t/4+8 → ∀ u : ℝ,
      process.real {ξ | u*realScale α t < BoxBounds.Z (clocksAt ξ) s (s+t) x y} ≤
        exp (1-u/C)
  saving : ∀ {D T : ℝ}, 0 ≤ D → 0 ≤ T →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {t : ℝ≥0} {s m : ℝ}, 1 ≤ t → 0 ≤ s → 0 ≤ m →
      ∀ S U : Set ℤ, Short S (D * realSpan α t) → Short U (D * realSpan α t) →
        ∀ u : ℝ, process.real (finds s ((m+T)*t) S U (-u*realScale α t)) ≤
          C*exp (C*m-u/4)
  rapid : ∀ {T : ℝ}, 0 ≤ T → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ {t : ℝ≥0} {s : ℝ}, 1 ≤ t → 0 ≤ s → ∀ R : ℝ, 1 ≤ R →
      ∀ x y : ℤ, R * realSpan α t ≤ |(y:ℝ)-x| →
        process.real (finds s (T*t) {x} {y} (c*R*realScale α t)) ≤ C*exp (-(c*R))
  clear : ∀ {T D : ℝ}, 0 ≤ T → 0 ≤ D →
    ∃ C : ℝ, 0 < C ∧ ∀ {t : ℝ≥0} {s : ℝ}, 1 ≤ t → 0 ≤ s →
      ∀ B : Box, Short B (D*realSpan α t) →
      process.real {ξ | ¬AllReach T t (realScale α t) s B (clocksAt ξ)} ≤ C*exp (-(t:ℝ)/512)
  simultaneous : ∀ T D : ℝ, ∃ C : ℝ, 1 ≤ C ∧
    ∀ {t : ℝ≥0} {s : ℝ}, 1 ≤ t → 0 ≤ s → ∀ B : Box, Short B (D*realSpan α t) →
      ∀ u : ℝ, 1 ≤ u → process.real {ξ | ¬AllBound T t (realScale α t) s B
        (clocksAt ξ) (C*u*realScale α t)} ≤ exp (-u)
  exponential : ∀ T D : ℝ, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {t : ℝ≥0} {s : ℝ}, 1 ≤ t → 0 ≤ s → ∀ B : Box, Short B (D*realSpan α t) →
    let a := realScale α t
    let X := fun ξ => supremum T t a s B (clocksAt ξ)
    AEMeasurable X process ∧ Integrable (fun ξ => exp (c/a*X ξ)) process ∧
      (∫ ξ, exp (c/a*X ξ) ∂process) ≤ C

theorem lemma_18_3 (hα : 0 < α) (hα' : α < 1/2) : Estimates α where
  point := by
    obtain ⟨C,hC,h⟩ := point
    exact ⟨C,hC,fun ht hs => h (admissible hα.le (by linarith) ht) hs⟩
  saving := by
    intro D T hD hT
    obtain ⟨C,hC,h⟩ := saving hD hT
    exact ⟨C,hC,fun ht hs hm => h (admissible hα.le (by linarith) ht) hs hm⟩
  rapid := by
    intro T hT
    obtain ⟨C,c,hC,hc,h⟩ := rapid hT
    exact ⟨C,c,hC,hc,fun ht hs => h (admissible hα.le (by linarith) ht) hs⟩
  clear := by
    intro T D hT hD
    obtain ⟨C,hC,h⟩ := clear hT hD
    exact ⟨C,hC,fun ht hs => h (admissible hα.le (by linarith) ht) hs⟩
  simultaneous := by
    intro T D
    obtain ⟨C,hC,h⟩ := simultaneous T D
    exact ⟨C,hC,fun ht hs => h (admissible hα.le (by linarith) ht) hs⟩
  exponential := by
    intro T D
    obtain ⟨c,C,hc,hC,h⟩ := supremum_exponential T D
    exact ⟨c,C,hc,hC,fun ht hs => h (admissible hα.le (by linarith) ht) hs⟩

end
end KPZ.EnvelopeBoxes
