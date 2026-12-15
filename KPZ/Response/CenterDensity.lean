module

public import KPZ.Response.RowFrequency

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

variable {N : ℝ≥0} {C : ℝ} {w : Window} {S : Set Points}

private theorem sections {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite ν] {s : Set X} {A : Set (X × Y)}
    (hs : MeasurableSet s) (hA : MeasurableSet A) :
    (∫⁻ x in s, ν (Prod.mk x ⁻¹' A) ∂μ) = μ.prod ν (A ∩ Prod.fst ⁻¹' s) := by
  rw [← lintegral_indicator hs,Measure.prod_apply (hA.inter (hs.preimage measurable_fst))]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ s
  · rw [Set.indicator_of_mem hx]
    exact congrArg ν (Set.ext fun y => (and_iff_left hx).symm)
  rw [Set.indicator_of_notMem hx]
  have he : Prod.mk x ⁻¹' (A ∩ Prod.fst ⁻¹' s) = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ h => hx h.2
  rw [he,measure_empty]

namespace Change

variable (a : Change N C w)

def attach (p : (Center × Center) × Pair × a.space) : Points × a.space :=
  (packPair (p.1,p.2.1),p.2.2)

theorem attach_law : MeasurePreserving a.attach
    ((centerPairs N).prod (freshLaw.prod a.ν)) ((pairLaw N).prod a.ν) :=
  ((packPair_law N).prod (MeasurePreserving.id a.ν)).comp
    ((measurePreserving_prodAssoc _ _ _).symm MeasurableEquiv.prodAssoc)

theorem fixed_centers (p : (Center × Center) × Pair × a.space) :
    (group (a.act (a.attach p))).1 = p.1 := by
  have h := a.support (packPair (p.1,p.2.1)) p.2.2
  exact Prod.ext h.1.symm h.2.1.symm

/-- The density inequality disintegrated over the pair of centers.
The exceptional center set may depend on S. -/
theorem center_density (hs : MeasurableSet S) :
    ∀ᵐ c ∂centerPairs N, (freshLaw.prod a.ν) {v | a.act (packPair (c,v.1),v.2) ∈ S} ≤
      ENNReal.ofReal C * freshLaw (sectionAt S c) := by
  let U := (a.act ∘ a.attach) ⁻¹' S
  let V := packPair ⁻¹' S
  have hu : MeasurableSet U := hs.preimage (a.measurable.comp a.attach_law.measurable)
  have hv : MeasurableSet V := hs.preimage (packPair_law N).measurable
  change (fun c => (freshLaw.prod a.ν) (Prod.mk c ⁻¹' U)) ≤ᵐ[centerPairs N]
    (fun c => ENNReal.ofReal C * freshLaw (Prod.mk c ⁻¹' V))
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (measurable_measure_prodMk_left hu)
    (fun s hsm _ => ?_)
  rw [lintegral_const_mul _ (measurable_measure_prodMk_left hv),sections _ _ hsm hu,
    sections _ _ hsm hv]
  let T := S ∩ (fun p => (group p).1) ⁻¹' s
  have ht : MeasurableSet T := hs.inter (hsm.preimage (group_law N).measurable.fst)
  have h := a.density T
  rw [Measure.map_apply a.measurable ht,smul_apply,smul_eq_mul,
    ← a.attach_law.measure_preimage (ht.preimage a.measurable).nullMeasurableSet,
    ← (packPair_law N).measure_preimage ht.nullMeasurableSet] at h
  have he : a.attach ⁻¹' (a.act ⁻¹' T) = U ∩ Prod.fst ⁻¹' s := by
    ext p
    exact and_congr Iff.rfl (iff_of_eq (congrArg (· ∈ s) (a.fixed_centers p)))
  rw [he] at h
  exact h

end Change

namespace Trial

variable {r η : ℝ} {a : Trial N C}

theorem risk_rare (hC : 0 ≤ C) (hr : 0 < r) (h : Rare N a.protectᶜ η) :
    Rare N {p | r < a.risk p} (C*η/r) := by
  filter_upwards [a.change.center_density a.protect_measurable.compl,h] with c hd hc
  let A := {v : Pair × a.change.space | a.change.act (packPair (c,v.1),v.2) ∉ a.protect}
  have ha : MeasurableSet A :=
    a.protect_measurable.compl.preimage (a.change.measurable.comp
      ((((packPair_law N).measurable.comp (measurable_const.prodMk measurable_fst))).prodMk
        measurable_snd))
  let f := fun u => a.change.ν (Prod.mk u ⁻¹' A)
  have hm : Measurable f := measurable_measure_prodMk_left ha
  have hs : sectionAt {p | r < a.risk p} c ⊆ {u | ENNReal.ofReal r ≤ f u} := by
    intro u hu
    change r < (f u).toReal at hu
    exact (ENNReal.ofReal_le_ofReal hu.le).trans ENNReal.ofReal_toReal_le
  have h₁ := mul_meas_ge_le_lintegral₀ (μ := freshLaw) hm.aemeasurable (ENNReal.ofReal r)
  change (freshLaw.prod a.change.ν) A ≤ _ at hd
  rw [Measure.prod_apply ha] at hd
  have h₂ := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (measure_ne_top freshLaw _)) (h₁.trans hd)
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hC,
    ENNReal.toReal_ofReal hr.le] at h₂
  rw [le_div_iff₀ hr,mul_comm]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hs) hr.le).trans
    (h₂.trans (mul_le_mul_of_nonneg_left hc hC))

theorem guarded_rare (hC : 0 ≤ C) (hr : 0 < r) (h : Rare N a.protectᶜ η) :
    Rare N (a.guarded r)ᶜ (η+C*η/r) := by
  refine (h.union (risk_rare hC hr h)).subset fun p hp => ?_
  refine or_iff_not_imp_left.mpr fun ha => ?_
  change r < a.risk p
  exact not_le.mp fun hh => hp ⟨not_not.mp ha,hh⟩

theorem guarded_outside {T : Set Tile} (hp : Outside T a.protect)
    (hf : ∀ ⦃p q⦄, SameOutside T p q →
      ∀ x, SameOutside T (a.change.act (p,x)) (a.change.act (q,x))) :
    Outside T (a.guarded r) := by
  intro p q h
  have he : a.risk p = a.risk q := by
    unfold risk
    congr 1
    ext x
    exact not_congr (hp (hf h x))
  exact and_congr (hp h) (iff_of_eq (congrArg (· ≤ r) he))

end Trial

namespace Trial

variable {M : ℕ} {r k : ℝ} {a : Fin M → Trial N C} {T : Fin M → Set Tile}
  {R : Fin M → Set Points}

/-- The row and protection estimates needed for (plex-safe).
Each T contains all spatial sites in the four time intervals. -/
structure Rows (a : Fin M → Trial N C) (T : Fin M → Set Tile)
    (R : Fin M → Set Points) (r k : ℝ) : Prop where
  parity : ∀ i j : Fin M, i ≠ j → i.val%2 = j.val%2 → Disjoint (T i) (T j)
  measurable : ∀ i, MeasurableSet (R i)
  test : ∀ i, Outside (T i)ᶜ (R i)
  protect : ∀ i, Outside (T i)ᶜ (a i).protect
  change : ∀ i ⦃p q⦄, SameOutside (T i)ᶜ p q →
    ∀ x, SameOutside (T i)ᶜ ((a i).change.act (p,x)) ((a i).change.act (q,x))
  fail : ∀ i, Rare N (R i)ᶜ (exp (-k))
  spoil : ∀ i, Rare N (a i).protectᶜ (exp (-k)/(1+C/r))

theorem Rows.regular_rare (h : Rows a T R r k)
    (hC : 0 ≤ C) (hr : 0 < r) (hk : 0 < k)
    {ε : ℝ} (he : Rare N (Frequent 100 (fun i => (a i).intervals))ᶜ ε) :
    Rare N (regular a R r)ᶜ (ε + 4 * exp ((M:ℝ)-k*M/200)) := by
  have hs (i) : Rare N ((a i).guarded r)ᶜ (exp (-k)) := by
    have hg := guarded_rare hC hr (h.spoil i)
    have h₀ : 0 < 1+C/r := by positivity
    convert hg using 1
    field_simp
  have h₁ := row_frequency hk h.parity h.test h.measurable h.fail
  have h₂ := row_frequency hk h.parity
    (fun i => guarded_outside (h.protect i) (h.change i)) (fun i => (a i).guarded_measurable r) hs
  unfold regular
  rw [Set.compl_inter,Set.compl_inter]
  rw [show ε+4*exp ((M:ℝ)-k*M/200) =
      ε+2*exp ((M:ℝ)-k*M/200)+2*exp ((M:ℝ)-k*M/200) by ring]
  exact (he.union h₁).union h₂

end Trial

end Coordinates

end Response

end
end KPZ
