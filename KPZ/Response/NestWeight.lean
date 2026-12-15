module

public import KPZ.Response.NestShift

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Nest

open Coarse
open scoped ENNReal Classical

open Annulus Truncation Marks

def sectionAt (E : Set Sample) (c : Center) := {x | (c,recenter c x) ∈ E}

variable {e : Experiment} {N n : ℝ≥0} {E : Set Sample} {F : Set Input} {c : Center}
    {d B : ℝ}

theorem section_measurable (he : MeasurableSet E) (c : Center) :
    MeasurableSet (sectionAt E c) :=
  he.preimage (measurable_const.prodMk (recenter_law c).measurable)

theorem one_center (e : Experiment) (he : MeasurableSet E) (hf : MeasurableSet F)
    (hc : c.2 ∈ Set.Ioc (0:ℝ) N) (hd : 0 ≤ d)
    (h : law.real (sectionAt E c \ F) ≤ d^2)
    (hB : NormBound (cutsLaw N c.2) (weightBound c.1) 2 B) :
    (∫⁻ y, E.indicator (density e N) (c,y) ∂law) ≤
      (∫⁻ x in F, Annulus.weight e N c.1 x c.2 ∂law) + ENNReal.ofReal (B*d) := by
  let P := sectionAt E c \ F
  let f : Input → ℝ := P.indicator (fun x => e.combined c.1 (split N c.2 x))
  have hp := (section_measurable he c).diff hf
  have hs := split_law N hc
  have hi : (∫⁻ x, ENNReal.ofReal (f x) ∂law) ≤ ENNReal.ofReal (B*d) := by
    refine restricted_lintegral hp hd h (hB.comp hs)
      (fun _ => by simp only [Function.comp_apply,weightBound]; positivity) ?_
    filter_upwards [hs.quasiMeasurePreserving.ae (marked_at _ _)] with x hx
    refine ⟨?_,fun hh => Set.indicator_of_notMem hh _⟩
    by_cases hu : x ∈ P
    · rw [show f x = _ from Set.indicator_of_mem hu _]
      exact add_le_add (e.X_bound hx _) (e.Y_bound _ _)
    rw [show f x = 0 from Set.indicator_of_notMem hu _]
    simp only [Function.comp_apply,weightBound]
    positivity
  rw [recenter_indicator e N c he,← lintegral_indicator hf]
  apply le_trans _ (add_le_add le_rfl hi)
  have hm : Measurable (fun x => Annulus.weight e N c.1 x c.2) :=
    (e.combined_measurable c.1).ennreal_ofReal.comp (split_measurable _ _)
  rw [← lintegral_add_left (hm.indicator hf)]
  apply lintegral_mono
  intro x
  change (sectionAt E c).indicator (fun y => Annulus.weight e N c.1 y c.2) x ≤
    F.indicator (fun y => Annulus.weight e N c.1 y c.2) x + ENNReal.ofReal (f x)
  by_cases hx : x ∈ sectionAt E c
  · rw [Set.indicator_of_mem hx]
    by_cases hF : x ∈ F
    · rw [Set.indicator_of_mem hF]
      exact le_self_add
    rw [show f x = e.combined c.1 (split N c.2 x) from
      Set.indicator_of_mem (show x ∈ P from ⟨hx,hF⟩) _]
    exact le_add_left le_rfl
  rw [Set.indicator_of_notMem hx]
  exact zero_le

theorem by_time (e : Experiment) (he : MeasurableSet E) (hf : MeasurableSet F)
    {a : ℝ} (ha : a ∈ Set.Ioc (0:ℝ) N) (hd : 0 ≤ d) {s : Box}
    (h : ∀ z : ℤ, law.real (sectionAt E (z,a) \ F) ≤ (if z ∈ s then d else 0)^2)
    (hB : ∀ z : ℤ, NormBound (cutsLaw N a) (weightBound z) 2 B) :
    (∑' z : ℤ, ∫⁻ y, E.indicator (density e N) ((z,a),y) ∂law) ≤
      (∫⁻ x in F, ∑' z, Annulus.weight e N z x a ∂law) + s.card * ENNReal.ofReal (B*d) := by
  have hl (z : ℤ) := one_center (c := (z,a)) e he hf ha
    (show 0 ≤ if z ∈ s then d else 0 by split <;> simp [hd]) (h z) (hB z)
  refine (tsum_le_tsum (g := fun z : ℤ => (∫⁻ x in F, Annulus.weight e N z x a ∂law) +
    ENNReal.ofReal (B * if z ∈ s then d else 0)) hl).trans_eq ?_
  rw [tsum_add,lintegral_tsum (f := fun z x => Annulus.weight e N z x a) (fun z =>
    ((e.combined_measurable z).ennreal_ofReal.comp (split_measurable _ _)).aemeasurable)]
  congr 1
  rw [tsum_eq_sum (s := s) (fun z hz => by simp [hz])]
  calc
    _ = ∑ _z ∈ s, ENNReal.ofReal (B*d) := Finset.sum_congr rfl fun z hz => by simp [hz]
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]

theorem weighted (e : Experiment) (he : MeasurableSet E) (hf : MeasurableSet F)
    (hd : 0 ≤ d) {s : Box}
    (h : ∀ c : Center, c.2 ∈ Set.Ioc (0:ℝ) N →
      law.real (sectionAt E c \ F) ≤ (if c.1 ∈ s then d else 0)^2)
    (hB : ∀ a ∈ Set.Ioc (0:ℝ) N, ∀ z : ℤ,
      NormBound (cutsLaw N a) (weightBound z) 2 B) :
    mass e N E ≤ (∫⁻ x in F, totalWeight e N x ∂law) + s.card * ENNReal.ofReal (B*d) * N := by
  rw [mass_eq e N he]
  have hi := lintegral_mono_ae ((ae_restrict_mem (μ := volume) measurableSet_Ioc).mono
    fun a ha => by_time e he hf ha hd (s := s) (fun z => h (z,a) ha) (hB _ ha))
  refine hi.trans_eq ?_
  rw [lintegral_add_right _ measurable_const,lintegral_const,Measure.restrict_apply_univ,
    Real.volume_Ioc]
  simp only [sub_zero,ENNReal.ofReal_coe_nnreal]
  congr 1
  exact (lintegral_lintegral_swap (f := fun x a => ∑' z, Annulus.weight e N z x a)
    (Measurable.tsum (Annulus.weight_measurable e N)).aemeasurable).symm

end Nest

end Coordinates

end Response

end
end KPZ
