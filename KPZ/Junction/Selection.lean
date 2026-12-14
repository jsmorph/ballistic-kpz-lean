module

public import KPZ.Junction.Payment

@[expose] public section

namespace KPZ.Junction

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local ProbabilityTheory
open scoped Classical

theorem measurable_choice {Ω α ι : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] {I : Ω → ι}
    {F : ι → Ω → α} (hi : Measurable I) (h : ∀ i, Measurable (F i)) :
    Measurable (fun ω => F (I ω) ω) := by
  have hm : Measurable (Function.uncurry F) := measurable_from_prod_countable_right h
  exact hm.comp (hi.prodMk measurable_id)

section

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Inhabited ι]

def first (p : ι → Prop) : ι :=
  if h : (Finset.univ.filter p).Nonempty then (Finset.univ.filter p).min' h else default

theorem first_spec {p : ι → Prop} (h : ∃ i, p i) : p (first p) := by
  obtain ⟨i,hi⟩ := h
  have hp : (Finset.univ.filter p).Nonempty :=
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  rw [first,dite_eq_left hp]
  exact (Finset.mem_filter.mp (Finset.min'_mem _ hp)).2

def least (x : ι → ℝ) : ι := first (fun i => ∀ j, x i ≤ x j)

theorem least_le (x : ι → ℝ) (i : ι) : x (least x) ≤ x i := by
  obtain ⟨k,_,hk⟩ := Finset.exists_min_image Finset.univ x Finset.univ_nonempty
  exact first_spec (p := fun i => ∀ j, x i ≤ x j) ⟨k,fun j => hk j (Finset.mem_univ _)⟩ i

theorem least_measurable [MeasurableSpace ι] : Measurable (least (ι := ι)) := by
  have hp : Measurable (fun x : ι → ℝ => fun i => ∀ j, x i ≤ x j) := by
    refine Measurable.of_eval fun i => Measurable.forall fun j => ?_
    exact measurableSet_setOfPred.mp (measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j))
  exact (measurable_of_countable first).comp hp

theorem minimum_tail {Λ : ℕ} {F : ι → Inputs → ℝ} {C u : ℝ}
    (hi : iIndepFun F (inputs Λ)) (hF : ∀ i, Small Λ (F i) C) (hu : 0 < u) :
    (inputs Λ).real {ω | u ≤ F (least (fun i => F i ω)) ω} ≤ (C/u)^Fintype.card ι := by
  have h (i : ι) : (inputs Λ).real (F i ⁻¹' Set.Ici u) ≤ C/u := by
    rw [le_div_iff₀ hu,mul_comm]
    have hp := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun ω => abs_nonneg (F i ω)) (hF i).int.abs u
    apply le_trans _ (hp.trans (hF i).bound)
    apply mul_le_mul_of_nonneg_left _ hu.le
    exact measureReal_mono (fun ω hω => le_trans (show u ≤ F i ω from hω) (le_abs_self _))
  have he := iIndepFun_iff_measure_inter_preimage_eq_mul.mp hi Finset.univ
    (sets := fun _ => Set.Ici u) (fun _ _ => measurableSet_Ici)
  apply le_trans (b := (inputs Λ).real (⋂ i ∈ Finset.univ, F i ⁻¹' Set.Ici u))
  · refine measureReal_mono fun ω hw => Set.mem_iInter₂.mpr fun i _ => ?_
    exact le_trans hw (least_le (fun j => F j ω) i)
  rw [measureReal_def,he,ENNReal.toReal_prod,← Finset.card_univ,← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg) (fun i _ => h i)

end

namespace Setup

variable (c : Setup)

def candidate (s : Bool) (z : Point) (P : ℕ) (i : Fin 32) := c.total s (offset s z i) P

def pick (s : Bool) (z : Point) (P : ℕ) (ω : Inputs) := least (fun i => c.candidate s z P i ω)

def selected (s : Bool) (z : Point) (P : ℕ) (ω : Inputs) := offset s z (c.pick s z P ω)

def low (s : Bool) (z : Point) (P : ℕ) (ω : Inputs) := c.total s (c.selected s z P ω) P ω

theorem candidate_indep (s : Bool) (z : Point) (P : ℕ) :
    iIndepFun (c.candidate s z P) (inputs c.Λ) :=
  Uses.iIndep (fun i => c.total_uses s (offset s z i) P)
    (fun i => (c.total_mean s (offset s z i) P).meas) (c.regions_disjoint s z P) c.Λ

theorem pick_measurable (s : Bool) (z : Point) (P : ℕ) : Measurable (c.pick s z P) :=
  least_measurable.comp (Measurable.of_eval fun i => (c.total_mean s (offset s z i) P).meas)

theorem selected_measurable (s : Bool) (z : Point) (P : ℕ) : Measurable (c.selected s z P) :=
  (measurable_of_countable (offset s z)).comp (c.pick_measurable _ _ _)

theorem low_measurable (s : Bool) (z : Point) (P : ℕ) : Measurable (c.low s z P) :=
  measurable_choice (F := c.candidate s z P) (c.pick_measurable _ _ _)
    (fun i => (c.total_mean s (offset s z i) P).meas)

theorem low_tail (s : Bool) (z : Point) (P : ℕ) {u : ℝ} (hu : 0 < u) :
    (inputs c.Λ).real {ω | u ≤ c.low s z P ω} ≤ (totalBound P/u)^32 := by
  simpa only [Fintype.card_fin,low,selected,pick,candidate] using minimum_tail (c.candidate_indep s z P)
    (fun i => c.total_mean s (offset s z i) P) hu

end Setup

end
end KPZ.Junction
