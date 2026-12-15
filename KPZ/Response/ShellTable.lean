module

public import KPZ.Response.ShellContinuity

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

variable {d : ComparisonData} {g : Descent} {r : ℝ≥0} {S T : Set ℝ} {y : Input}
    {B A C P ε δ K τ u v : ℝ}

theorem Controls.mono (h : Controls S y r B A C ε δ) (hr : 0 < r) (hu : 1 ≤ u)
    (hB : u ≤ B) (hε : ε ≤ v) : Controls S y r u A C v δ := by
  have hi {x : ℤ} (hx : NearZero r u x) := hx.mono hr hB
  have hb := mul_le_mul_of_nonneg_right (neg_le_neg hB) (beta_pos r).le
  have h₀ := mul_le_mul_of_nonneg_right hε (beta_pos r).le
  have h₁ := mul_le_mul_of_nonneg_right hε (spatialWidth_pos hr).le
  refine ⟨⟨hu,hB.trans h.compact.le,h.compact.large,fun _ _ ha ht _ _ hx hz =>
      h.compact.join ha ht (hi hx) (hi hz),fun _ _ ha _ _ hw hz he =>
      h.compact.range ha hw (hz.imp hi hi) he,fun _ _ ha _ _ hw hz =>
      h.compact.cap ha hw (hz.imp hi hi)⟩,
    ⟨fun _ _ ha ht _ _ hw hz => (h.brief.short ha ht hw (hz.imp hi hi)).trans h₀,
      fun _ _ ha ht _ _ hw hz he =>
        (h.brief.motion ha ht hw (hz.imp hi hi) (hb.trans he)).trans h₁,?_⟩,?_⟩
  · intro a ha ht ht' i hx
    obtain ⟨w,hw,hw',h₂,h₃⟩ := h.brief.loop ha ht ht' (hi hx)
    exact ⟨w,hw,hw',by linarith only [h₀,h₂],h₃⟩
  intro a b u v ha hv ht h₂ h₃ i j x z hi' hj hx hz h₄ h₅ w hw hw'
  obtain ⟨t,ht,ht',h₆,h₇⟩ := h.perturb ha hv ht h₂ h₃ (hi hi') (hi hj) (hi hx) (hi hz)
    h₄ h₅ hw hw'
  exact ⟨t,ht,ht',by linarith only [h₀,h₆],h₇⟩

theorem Table.available (f : Table d P) (hP : 1 ≤ P) (K : ℝ) (hτ : 0 < τ) :
    ∀ᶠ r : ℝ≥0 in atTop, ∀ {T y}, Test d (Band.cuts T) y r →
      ∀ ⦃B ε : ℝ⦄, B ≤ K → τ ≤ ε → ∀ ⦃u : ℝ⦄, 1 ≤ u → u ≤ B+P →
      Controls (Band.cuts T) y r u (f.A ⌈B⌉₊) ((f.modulus hP).C B) ε ((f.modulus hP).δ B ε) := by
  have h : ∀ᶠ r : ℝ≥0 in atTop, ∀ j ∈ Set.Iic ⌈K⌉₊, ∀ k ∈ Set.Iic ⌈1/τ⌉₊,
      ∀ {T y}, Test d (Band.cuts T) y r →
      Controls (Band.cuts T) y r (j+P) (f.A j) (f.C j) (precision k) (f.δ j k) :=
    (eventually_all_finite (Set.finite_Iic _)).mpr fun j _ =>
      (eventually_all_finite (Set.finite_Iic _)).mpr fun k _ => f.valid j k
  filter_upwards [h] with r hr T y hy B ε hB he u hu hu'
  exact (hr _ (Nat.ceil_mono hB) _ (Nat.ceil_mono (one_div_le_one_div_of_le hτ he)) hy).mono
    hy.positive hu (hu'.trans (add_le_add (Nat.le_ceil B) le_rfl))
      (precision_le (hτ.trans_le he))

theorem Table.controls (f : Table d P) (hP : 1 ≤ P) (K : ℝ) (hτ : 0 < τ) :
    ∀ᶠ r : ℝ≥0 in atTop, ∀ {T y}, Test d (Band.cuts T) y r →
      ∀ ⦃B ε : ℝ⦄, 1 ≤ B → B ≤ K → τ ≤ ε →
      Controls (Band.cuts T) y r B (f.A ⌈B⌉₊) ((f.modulus hP).C B) ε ((f.modulus hP).δ B ε) := by
  filter_upwards [f.available hP K hτ] with r hr T y hy B ε hb hB he
  exact hr hy hB he hb (le_add_of_nonneg_right (zero_le_one.trans hP))

end Shell

end Coordinates

end Response

end
end KPZ
