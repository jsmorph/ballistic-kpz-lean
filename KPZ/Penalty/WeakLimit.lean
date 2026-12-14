module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

@[expose] public section

namespace KPZ.Penalty

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

namespace Weak

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : ℕ → X → ℝ}

/-- A sequence bounded in L¹. -/
structure Bounded (μ : Measure X) (f : ℕ → X → ℝ) : Prop where
  measurable : ∀ n, Measurable (f n)
  integrable : ∀ n, Integrable (f n) μ
  bound : ∃ C : ℝ, ∀ n, (∫ x, |f n x| ∂μ) ≤ C

theorem Bounded.const {u : X → ℝ} (hm : Measurable u) (hi : Integrable u μ) :
    Bounded μ (fun _ => u) :=
  ⟨fun _ => hm,fun _ => hi,⟨_,fun _ => le_rfl⟩⟩

theorem Bounded.neg (hf : Bounded μ f) : Bounded μ (-f) := by
  obtain ⟨C,hC⟩ := hf.bound
  exact ⟨fun n => (hf.measurable n).neg,fun n => (hf.integrable n).neg,
    C,fun n => by simpa using hC n⟩

theorem Bounded.add (hf : Bounded μ f) (hg : Bounded μ g) : Bounded μ (f+g) := by
  obtain ⟨C,hC⟩ := hf.bound
  obtain ⟨D,hD⟩ := hg.bound
  refine ⟨fun n => (hf.measurable n).add (hg.measurable n),
    fun n => (hf.integrable n).add (hg.integrable n),C+D,?_⟩
  intro n
  have hi := (hf.integrable n).abs
  have hj := (hg.integrable n).abs
  apply (integral_mono ((hf.integrable n).add (hg.integrable n)).abs (hi.add hj)
    (fun x => abs_add_le (f n x) (g n x))).trans
  simp only [Pi.add_apply]
  rw [integral_add hi hj]
  exact add_le_add (hC n) (hD n)

theorem Bounded.sub (hf : Bounded μ f) (hg : Bounded μ g) : Bounded μ (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem Bounded.comp (hf : Bounded μ f) {e : X → X} (he : MeasurePreserving e μ μ)
    (he' : MeasurableEmbedding e) : Bounded μ (fun n x => f n (e x)) := by
  obtain ⟨C,hC⟩ := hf.bound
  refine ⟨fun n => (hf.measurable n).comp he.measurable,
    fun n => he.integrable_comp_of_integrable (hf.integrable n),C,?_⟩
  intro n
  rw [he.integral_comp he' (fun x => |f n x|)]
  exact hC n

def positive (μ : Measure X) (u : X → ℝ) : FiniteMeasure X :=
  open Classical in
  if h : Integrable u μ then
    ⟨μ.withDensity (fun x => ENNReal.ofReal (u x)),isFiniteMeasure_withDensity h.lintegral_lt_top.ne⟩
  else 0

theorem positive_coe {u : X → ℝ} (hu : Integrable u μ) :
    (positive μ u : Measure X) = μ.withDensity (fun x => ENNReal.ofReal (u x)) := by
  simp [positive,hu]

theorem positive_mass {u : X → ℝ} (hu : Integrable u μ) :
    ((positive μ u).mass:ℝ) = (∫⁻ x, ENNReal.ofReal (u x) ∂μ).toReal := by
  rw [← ENNReal.coe_toReal,FiniteMeasure.ennreal_mass,positive_coe hu,
    withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]

theorem positive_mass_le {u : X → ℝ} (hu : Integrable u μ) :
    ((positive μ u).mass:ℝ) ≤ ∫ x, |u x| ∂μ := by
  rw [positive_mass hu,integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun _ => abs_nonneg _) hu.abs.aestronglyMeasurable]
  exact ENNReal.toReal_mono hu.abs.lintegral_lt_top.ne
    (lintegral_mono fun _ => ENNReal.ofReal_le_ofReal (le_abs_self _))

def density (μ : Measure X) (ν : FiniteMeasure X) (x : X) :=
  ((ν : Measure X).rnDeriv μ x).toReal

theorem density_measurable (μ : Measure X) (ν : FiniteMeasure X) :
    Measurable (density μ ν) :=
  (Measure.measurable_rnDeriv _ _).ennreal_toReal

theorem density_integrable (μ : Measure X) (ν : FiniteMeasure X) :
    Integrable (density μ ν) μ :=
  integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv _ _).aemeasurable
    (lt_of_le_of_lt Measure.lintegral_rnDeriv_le (measure_lt_top _ _)).ne

theorem integral_density_le (μ : Measure X) (ν : FiniteMeasure X) :
    (∫ x, density μ ν x ∂μ) ≤ (ν.mass:ℝ) := by
  rw [integral_eq_lintegral_of_nonneg_ae (f := density μ ν)
    (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
    (density_measurable μ ν).aestronglyMeasurable,
    ← ENNReal.coe_toReal,FiniteMeasure.ennreal_mass]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  exact le_trans (lintegral_mono fun _ => ENNReal.ofReal_toReal_le) Measure.lintegral_rnDeriv_le

theorem density_add [IsFiniteMeasure μ] (ν ρ : FiniteMeasure X) :
    density μ (ν+ρ) =ᵐ[μ] density μ ν + density μ ρ := by
  filter_upwards [Measure.rnDeriv_add (ν : Measure X) (ρ : Measure X) μ,
    (ν : Measure X).rnDeriv_lt_top μ,(ρ : Measure X).rnDeriv_lt_top μ] with x he hν hρ
  simp only [density,FiniteMeasure.toMeasure_add,he,Pi.add_apply,ENNReal.toReal_add hν.ne hρ.ne]

variable [TopologicalSpace X] [BorelSpace X]

/-- A common ultrafilter keeps algebraic identities between the weak limits. -/
def limit (μ : Measure X) (f : ℕ → X → ℝ) : FiniteMeasure X :=
  limUnder (Ultrafilter.of (atTop : Filter ℕ)) (fun n => positive μ (f n))

theorem limit_const (μ : Measure X) (u : X → ℝ) [HasOuterApproxClosed X] :
    limit μ (fun _ => u) = positive μ u :=
  tendsto_const_nhds.limUnder_eq

variable [T2Space X] [CompactSpace X] [HasOuterApproxClosed X]

theorem Bounded.converges (hf : Bounded μ f) :
    Tendsto (fun n => positive μ (f n)) (Ultrafilter.of (atTop : Filter ℕ)) (𝓝 (limit μ f)) := by
  obtain ⟨C,hC⟩ := hf.bound
  have h := isCompact_setOfPred_finiteMeasure_le_of_compactSpace X C.toNNReal
  obtain ⟨ν,_,hν⟩ := isCompact_iff_ultrafilter_le_nhds.mp h
    ((Ultrafilter.of (atTop : Filter ℕ)).map (fun n => positive μ (f n))) (by
      rw [Ultrafilter.coe_map,le_principal_iff,mem_map]
      exact Eventually.of_forall fun n => NNReal.coe_le_coe.mp
        (((positive_mass_le (hf.integrable n)).trans (hC n)).trans (Real.le_coe_toNNReal C)))
  have ht : Tendsto (fun n => positive μ (f n)) (Ultrafilter.of (atTop : Filter ℕ)) (𝓝 ν) := hν
  rwa [limit,ht.limUnder_eq]

end Weak

end
end KPZ.Penalty
