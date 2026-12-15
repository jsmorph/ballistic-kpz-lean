module

public import KPZ.Response.ResponseWeight

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Marks

namespace Experiment

open scoped ENNReal

abbrev Site := ℤ × Slices

def siteLaw (N : ℝ≥0) : Measure Site := Measure.count.prod (law 0 N)

instance (N : ℝ≥0) : SigmaFinite (siteLaw N) := by unfold siteLaw; infer_instance

variable {e : Experiment} {N : ℝ≥0} {g : ℝ} {R : ℕ}

theorem Admissible.separated (h : e.Admissible R g) (hg : 0 < g) : e.Separated := by
  rw [separated_iff]
  intro i hi
  exact_mod_cast sub_pos.mp (hg.trans_le (h.2 i hi).2)

theorem site_integral {F : ℤ → Slices → ℝ} {a : ℝ}
    (hm : ∀ z, Measurable (F z)) (hn : ∀ z p, 0 ≤ F z p) (ha : 0 ≤ a)
    (hs : weightMass N F = ENNReal.ofReal a) :
    Integrable (Function.uncurry F) (siteLaw N) ∧
      (∫ q, F q.1 q.2 ∂siteLaw N) = a := by
  have hm' : Measurable (Function.uncurry F) := measurable_from_prod_countable_right hm
  have hn' : 0 ≤ᵐ[siteLaw N] Function.uncurry F := ae_of_all _ (fun q => hn q.1 q.2)
  have h : ∫⁻ q, ENNReal.ofReal (Function.uncurry F q) ∂siteLaw N = ENNReal.ofReal a := by
    rw [siteLaw,lintegral_prod_symm _ hm'.ennreal_ofReal.aemeasurable,← hs,weightMass_eq N hm]
    simp only [lintegral_count,Function.uncurry_apply_pair]
  exact ⟨⟨hm'.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hn').mpr
    (h.trans_lt ENNReal.ofReal_lt_top)⟩,(integral_eq_lintegral_of_nonneg_ae hn'
      hm'.aestronglyMeasurable).trans ((congrArg ENNReal.toReal h).trans (ENNReal.toReal_ofReal ha))⟩

theorem site_X {κ : RightList} {e : Experiment κ} (he : e.Separated) (N : ℝ≥0) :
    Integrable (Function.uncurry e.X) (siteLaw N) ∧
      (∫ q, e.X q.1 q.2 ∂siteLaw N) = e.response N :=
  site_integral e.X_measurable e.X_nonneg (response_nonneg he N) (response_sum he N)

theorem site_Y {κ : RightList} {e : Experiment κ} (he : e.Separated) (N : ℝ≥0) :
    Integrable (Function.uncurry e.Y) (siteLaw N) ∧
      (∫ q, e.Y q.1 q.2 ∂siteLaw N) = e.merger N :=
  site_integral e.Y_measurable e.Y_nonneg measureReal_nonneg (merger_sum he N)

/-- Truncated weights on the bulk, extended by zero elsewhere.  The sample
may retain clock times and intermediate cuts beyond the marked slices. -/
structure Bulk {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (e : Experiment) (N : ℝ≥0)
    (δ : ℝ) where
  site : Ω → Site
  law : MeasurePreserving site μ (siteLaw N)
  X : Ω → ℝ
  Y : Ω → ℝ
  measurable_X : Measurable X
  measurable_Y : Measurable Y
  X_nonneg : ∀ ω, 0 ≤ X ω
  Y_nonneg : ∀ ω, 0 ≤ Y ω
  X_le : ∀ᵐ ω ∂μ, X ω ≤ e.X (site ω).1 (site ω).2
  Y_le : ∀ᵐ ω ∂μ, Y ω ≤ e.Y (site ω).1 (site ω).2
  lost : (∫ ω, (e.X (site ω).1 (site ω).2 - X ω) +
    (e.Y (site ω).1 (site ω).2 - Y ω) ∂μ) ≤ δ

namespace Bulk

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {δ : ℝ}

theorem x_integrable (b : Bulk μ e N δ) (he : e.Separated) : Integrable b.X μ :=
  (b.law.integrable_comp_of_integrable (site_X he N).1).mono_nonneg
    b.measurable_X.aestronglyMeasurable (ae_of_all _ b.X_nonneg) b.X_le

theorem y_integrable (b : Bulk μ e N δ) (he : e.Separated) : Integrable b.Y μ :=
  (b.law.integrable_comp_of_integrable (site_Y he N).1).mono_nonneg
    b.measurable_Y.aestronglyMeasurable (ae_of_all _ b.Y_nonneg) b.Y_le

def x (b : Bulk μ e N δ) := ∫ ω, b.X ω ∂μ
def y (b : Bulk μ e N δ) := ∫ ω, b.Y ω ∂μ

theorem x_nonneg (b : Bulk μ e N δ) : 0 ≤ b.x := integral_nonneg b.X_nonneg
theorem y_nonneg (b : Bulk μ e N δ) : 0 ≤ b.y := integral_nonneg b.Y_nonneg

theorem lost_mass (b : Bulk μ e N δ) (he : e.Separated) :
    b.x ≤ e.response N ∧ b.y ≤ e.merger N ∧
      (e.response N - b.x) + (e.merger N - b.y) ≤ δ := by
  let F := Function.uncurry e.X
  let G := Function.uncurry e.Y
  have hF : Integrable (fun ω => F (b.site ω)) μ :=
    b.law.integrable_comp_of_integrable (site_X he N).1
  have hG : Integrable (fun ω => G (b.site ω)) μ :=
    b.law.integrable_comp_of_integrable (site_Y he N).1
  have hf : (∫ ω, F (b.site ω) ∂μ) = e.response N :=
    (integral_preserving b.law (show Measurable F from
      measurable_from_prod_countable_right e.X_measurable)).trans (site_X he N).2
  have hg : (∫ ω, G (b.site ω) ∂μ) = e.merger N :=
    (integral_preserving b.law (show Measurable G from
      measurable_from_prod_countable_right e.Y_measurable)).trans (site_Y he N).2
  have hx := b.x_integrable he
  have hy := b.y_integrable he
  rw [← hf,← hg]
  refine ⟨integral_mono_ae hx hF b.X_le,integral_mono_ae hy hG b.Y_le,?_⟩
  rw [x,y,← integral_sub hF hx,← integral_sub hG hy]
  exact (integral_add (hF.sub hx) (hG.sub hy)).symm.trans_le b.lost

end Bulk

end Experiment

end Response

end
end KPZ
