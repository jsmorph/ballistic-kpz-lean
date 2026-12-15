module

public import KPZ.Response.ShellTable

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

open KPZ.Response.Trials

namespace Shell

open Calibration Fields Comparison.Endpoint Comparison.Shape Annulus Geometry
open Band

variable {d : ComparisonData} {g : Descent} {r : ℝ≥0} {T : Set ℝ} {y : Input}
    {B A C P ε δ K τ : ℝ}

theorem Table.bounded (f : Table d P) (hP : 1 ≤ P) (K : ℝ) (hτ : 0 < τ) :
    ∀ᶠ r : ℝ≥0 in atTop, ∀ {T y}, Test d (Band.cuts T) y r →
      Geometry.Local (Band.cuts T) y r K τ (f.modulus hP) := by
  filter_upwards [f.controls hP K hτ] with r h T y hy
  constructor
  · intro B hB hK a b ha ht i j hi hj
    have hc := (h hy hB hK le_rfl).compact
    obtain ⟨w,hw,hw',he,hm⟩ := hc.join (wide ha) ht hi hj
    exact ⟨w,hw,hw',(mul_le_mul_of_nonneg_right (neg_le_neg
      ((le_add_of_nonneg_right zero_le_one).trans hc.large)) (beta_pos _).le).trans he,hm⟩
  · intro B ε hB hK he _ a b u v ha hv ht _
    exact (h hy hB hK he).perturb (wide ha) (wide hv) ht
  · intro B hB hK a b ha
    exact (h hy hB hK le_rfl).compact.cap (wide ha)
  · intro B ε hB hK he _ a b ha
    exact (h hy hB hK he).brief.short (wide ha)
  · intro B hB hK a b ha i w hw hi hm
    exact (h hy hB hK le_rfl).compact.boxed (wide ha) hw hi hm
  · intro B ε hB hK he _ a b ha
    exact (h hy hB hK he).brief.motion (wide ha)
  intro B ε hB hK he _ a ha ht
  exact (h hy hB hK he).brief.loop (wide ha)
    ((mul_pos hτ (NNReal.coe_pos.mpr hy.positive)).trans_le ht)

theorem Table.displacement (f : Table d P) (hP : 1 ≤ P) (hτ : 0 < τ) :
    ∀ᶠ r : ℝ≥0 in atTop, ∀ {T y}, Test d (Band.cuts T) y r →
      ∀ ⦃ε⦄, τ ≤ ε → Motion (Band.cuts T) y r P P ε ((f.modulus hP).δ 1 ε) := by
  filter_upwards [f.available hP 1 hτ] with r h T y hy ε he a b ha ht i w hw hm hc
  exact (h hy le_rfl he hP (le_add_of_nonneg_left zero_le_one)).brief.motion
    ha ht hw (.inl hm.start) hc

theorem local_bounds (he : d.ε = g.ε) (hP : 1 ≤ P) :
    ∃ μ : Modulus, P ≤ μ.C 1 ∧ ∀ K : ℝ, ∀ ⦃τ⦄, 0 < τ →
      ∀ᶠ r : ℝ≥0 in atTop, ∀ {T y}, Test d (Band.cuts T) y r →
        Geometry.Local (Band.cuts T) y r K τ μ ∧
        ∀ ⦃ε⦄, τ ≤ ε → Motion (Band.cuts T) y r P P ε (μ.δ 1 ε) := by
  obtain ⟨f⟩ := table he hP
  refine ⟨f.modulus hP,?_,?_⟩
  · exact le_trans (by linarith only [Nat.cast_nonneg (α := ℝ) (⌈(1:ℝ)⌉₊)])
      (f.large ⌈(1:ℝ)⌉₊)
  intro K τ hτ
  filter_upwards [f.bounded hP K hτ,f.displacement hP hτ] with r h h' T y hy
  exact ⟨h hy,h' hy⟩

end Shell

end Coordinates

end Response

end
end KPZ
