module

public import KPZ.Response.DisjointBins
public import KPZ.Response.RefinedReads

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Rings

private theorem inner_product {X : Type} [MeasurableSpace X] [TopologicalSpace X]
    [PolishSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] :
    (μ.prod μ).InnerRegular := inferInstance

variable {A D : Set (Input × Input)}

/-- If a pair of regular subconfigurations witnesses an event whenever they
are enlarged independently, disjoint occurrence costs at most the probability
of that event for two independent inputs. -/
theorem bound (hm : MeasurableSet A)
    (h : ∀ᵐ q ∂law.prod law, ∀ p ∈ D, Regular p.1 → Regular p.2 → p ≤ q → q ∈ A) :
    law (pieces D) ≤ (law.prod law) A := by
  let := input_borel
  let μ := law.prod law
  let : μ.InnerRegular := inner_product law
  have h₁ : MeasurePreserving Prod.fst μ law := measurePreserving_fst
  have h₂ : MeasurePreserving Prod.snd μ law := measurePreserving_snd
  have he := h.and ((h₁.quasiMeasurePreserving.ae regular).and
    (h₂.quasiMeasurePreserving.ae regular))
  obtain ⟨N,hn,hnm,hnz⟩ := exists_measurable_superset_of_null (ae_iff.mp he)
  have heq : μ Aᶜ = μ (Aᶜ ∩ Nᶜ) := by
    refine measure_congr ?_
    have hh : ∀ᵐ x ∂μ, x ∉ N := ae_iff.mpr (by simpa)
    filter_upwards [hh] with x hx using ⟨fun h => ⟨h,hx⟩,And.left⟩
  let D' := {p ∈ D | Regular p.1 ∧ Regular p.2}
  have hd : pieces D ⊆ pieces D' := by
    rintro y ⟨p,hp,h₁,h₂,ho⟩
    exact ⟨p,⟨hp,h₁,h₂⟩,h₁,h₂,ho⟩
  have hle : μ Aᶜ ≤ 1 - law (pieces D') := by
    rw [heq,(hm.compl.inter hnm.compl).measure_eq_iSup_isCompact μ]
    refine iSup_le fun K => iSup_le fun hk => iSup_le fun hc => ?_
    have hgood (q) (hq : q ∈ K) :
        (∀ p ∈ D, Regular p.1 → Regular p.2 → p ≤ q → q ∈ A) ∧ Regular q.1 ∧ Regular q.2 :=
      by_contra fun he => (hk hq).2 (hn he)
    have hh : law (pieces D') ≤ μ Kᶜ :=
      compact_bound hc (fun q hq => (hgood q hq).2) fun p hp q hq hle =>
        (hk hq).1 ((hgood q hq).1 p hp.1 hp.2.1 hp.2.2 hle)
    refine le_trans ?_ (tsub_le_tsub_left hh 1)
    rw [prob_compl_eq_one_sub hc.measurableSet,
      ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]
  refine (measure_mono hd).trans ?_
  have hh := tsub_le_tsub_left hle 1
  rw [prob_compl_eq_one_sub hm,ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one,
    ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one] at hh
  exact hh

def Increasing (A : Set Input) : Prop :=
  ∀ ⦃x y⦄, Regular x → Regular y → x ≤ y → x ∈ A → y ∈ A

/-- The van den Berg–Kesten inequality for ring-disjoint witnesses in the
Poisson clock process. -/
theorem bk {U V : Set Input} (hi : Increasing U) (hj : Increasing V) :
    law (pieces (U ×ˢ V)) ≤ law U * law V := by
  rw [← measure_toMeasurable U,← measure_toMeasurable V,← Measure.prod_prod]
  apply bound ((measurableSet_toMeasurable _ _).prod (measurableSet_toMeasurable _ _))
  have h₁ : MeasurePreserving Prod.fst (law.prod law) law := measurePreserving_fst
  have h₂ : MeasurePreserving Prod.snd (law.prod law) law := measurePreserving_snd
  filter_upwards [h₁.quasiMeasurePreserving.ae regular,h₂.quasiMeasurePreserving.ae regular]
    with _ hx hy p hp hr hs h
  exact ⟨subset_toMeasurable _ _ (hi hr hx h.1 hp.1),
    subset_toMeasurable _ _ (hj hs hy h.2 hp.2)⟩

theorem bk_real {U V : Set Input} (hi : Increasing U) (hj : Increasing V) :
    law.real (pieces (U ×ˢ V)) ≤ law.real U * law.real V := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
    (bk hi hj)
  rw [ENNReal.toReal_mul] at h
  exact h

end Rings

end Coordinates

end Response

end
end KPZ
