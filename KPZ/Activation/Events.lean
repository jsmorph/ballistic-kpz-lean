module

public import KPZ.Activation.Average
public import KPZ.Local.Independent

@[expose] public section

namespace KPZ.Activation

open MeasureTheory ProbabilityTheory Set Penalty Road Local
open scoped Classical
noncomputable section

variable {Λ : ℕ} {S T : Set Point} {A B : Set Inputs} {q p : ℝ}

structure Event (S : Set Point) (A : Set Inputs) : Prop where
  meas : MeasurableSet A
  uses : Uses S (fun ω => ω ∈ A)

def ind (A : Set Inputs) : Inputs → ℝ := A.indicator (fun _ => 1)

theorem ind_eq (A : Set Inputs) (ω : Inputs) : ind A ω = if ω ∈ A then 1 else 0 := rfl

theorem unit_ind (h : MeasurableSet A) : UnitTest (ind A) := by
  refine ⟨measurable_const.indicator h,fun ω => ?_⟩
  rw [ind_eq]
  split <;> simp

theorem integral_ind (h : MeasurableSet A) (Λ : ℕ) :
    (∫ ω, ind A ω ∂inputs Λ) = (inputs Λ).real A :=
  integral_indicator_one h

theorem ind_mul (A B : Set Inputs) : ind (A ∩ B) = ind A * ind B := by
  funext ω
  by_cases ha : ω ∈ A <;> simp [ind_eq,ha]

namespace Event

theorem mono (h : Event S A) (he : S ⊆ T) : Event T A :=
  ⟨h.meas,h.uses.mono he⟩

theorem compl (h : Event S A) : Event S Aᶜ :=
  ⟨h.meas.compl,h.uses.comp Not⟩

theorem inter (h : Event S A) (k : Event S B) : Event S (A ∩ B) :=
  ⟨h.meas.inter k.meas,(h.uses.pair k.uses).comp (fun p => p.1 ∧ p.2)⟩

theorem uses_ind (h : Event S A) : Uses S (ind A) := by
  intro ω η he
  simp only [ind_eq,h.uses ω η he]

theorem prob_inter (h : Event S A) (k : Event T B) (hd : Disjoint S T) (Λ : ℕ) :
    (inputs Λ).real (A ∩ B) = (inputs Λ).real A * (inputs Λ).real B := by
  have ha := (unit_ind h.meas).meas
  have hb := (unit_ind k.meas).meas
  rw [← integral_ind h.meas Λ,← integral_ind k.meas Λ,← integral_ind (h.meas.inter k.meas) Λ,
    ind_mul]
  exact (h.uses_ind.independent k.uses_ind ha hb hd Λ).integral_mul_eq_mul_integral
    ha.aestronglyMeasurable hb.aestronglyMeasurable

variable {ι : Type*} [Fintype ι] {R : ι → Set Point} {E : ι → Set Inputs}

theorem union (h : ∀ i, Event (R i) (E i)) : Event (⋃ i, R i) (⋃ i, E i) := by
  refine ⟨MeasurableSet.iUnion fun i => (h i).meas,?_⟩
  intro ω η he
  refine propext ?_
  simp only [mem_iUnion]
  exact exists_congr fun i => Iff.of_eq ((h i).uses _ _ fun p hp => he p (mem_iUnion.mpr ⟨i,hp⟩))

theorem intersection (h : ∀ i, Event (R i) (E i)) : Event (⋃ i, R i) (⋂ i, E i) := by
  simpa only [compl_iUnion,compl_compl] using (union fun i => (h i).compl).compl

theorem prob_iInter (h : ∀ i, Event (R i) (E i))
    (hd : Pairwise fun i j => Disjoint (R i) (R j)) (Λ : ℕ) :
    (inputs Λ).real (⋂ i, E i) = ∏ i, (inputs Λ).real (E i) := by
  have hi := Uses.iIndep (fun i => (h i).uses) (fun i => measurableSet_setOfPred.mp (h i).meas) hd Λ
  have he := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hi) Finset.univ
    (sets := fun _ => {p : Prop | p}) (fun _ _ => measurableSet_setOfPred.mpr measurable_id)
  change inputs Λ (⋂ i ∈ (Finset.univ : Finset ι), E i) = ∏ i, inputs Λ (E i) at he
  simpa [Measure.real,ENNReal.toReal_prod] using
    congrArg ENNReal.toReal he

end Event

def low (Λ : ℕ) (S : Set Point) (A : Set Inputs) (q : ℝ) :=
  {ω | avg Λ S (ind A) ω < q}

theorem low_exterior (ha : MeasurableSet A) (Λ : ℕ) (S : Set Point) (q : ℝ) :
    Event Sᶜ (low Λ S A q) :=
  ⟨measurableSet_lt (((unit_ind ha).avg Λ S).meas) measurable_const,
    (exterior Λ S (ind A)).comp (fun x => x < q)⟩

theorem low_inter (ha : MeasurableSet A) (Λ : ℕ) (S : Set Point) (q : ℝ) :
    (inputs Λ).real (low Λ S A q ∩ A) ≤ q * (inputs Λ).real (low Λ S A q) := by
  have hl := low_exterior ha Λ S q
  have hp := (unit_ind ha).avg Λ S
  have hb := unit_ind hl.meas
  rw [← integral_ind (hl.meas.inter ha) Λ,ind_mul,← (hb.mul (unit_ind ha)).integral_avg Λ S,
    avg_mul hl.uses_ind,← integral_ind hl.meas Λ,← integral_const_mul]
  refine integral_mono ((hb.mul hp).int Λ) ((hb.int Λ).const_mul q) fun ω => ?_
  by_cases h : ω ∈ low Λ S A q
  · have he : avg Λ S (ind A) ω < q := h
    simpa [ind_eq,h] using he.le
  simp [ind_eq,h]

end
end KPZ.Activation
