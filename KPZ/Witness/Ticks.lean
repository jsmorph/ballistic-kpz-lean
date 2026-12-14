module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Data.List.OfFn

@[expose] public section

namespace KPZ.Witness

open MeasureTheory Filter
open scoped ENNReal
noncomputable section

variable {X : Type*}

scoped instance : MeasurableSpace (List X) := ⊤
scoped instance : DiscreteMeasurableSpace (List X) := ⟨fun _ => trivial⟩

variable [MeasurableSpace X] [Countable X] [DiscreteMeasurableSpace X] (μ : Measure X)

def ticks (n : ℕ) : Measure (List X) := (Measure.pi fun _ : Fin n => μ).map List.ofFn

theorem ofFn_ticks (n : ℕ) :
    MeasurePreserving List.ofFn (Measure.pi fun _ : Fin n => μ) (ticks μ n) :=
  ⟨.of_discrete,rfl⟩

theorem ticks_length (n : ℕ) : ∀ᵐ w ∂ticks μ n, w.length = n := by
  rw [ticks,ae_map_iff Measurable.of_discrete.aemeasurable .of_discrete]
  exact Eventually.of_forall fun _ => List.length_ofFn

variable [IsProbabilityMeasure μ]

instance (n : ℕ) : IsProbabilityMeasure (ticks μ n) :=
  (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance

omit [Countable X] [DiscreteMeasurableSpace X] in
theorem fin_append (m n : ℕ) :
    MeasurePreserving (fun p : (Fin m → X) × (Fin n → X) => Fin.append p.1 p.2)
      ((Measure.pi fun _ : Fin m => μ).prod (Measure.pi fun _ : Fin n => μ))
      (Measure.pi fun _ : Fin (m+n) => μ) := by
  have h := (measurePreserving_piCongrLeft (fun _ : Fin (m+n) => μ) finSumFinEquiv).comp
    (measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin m ⊕ Fin n => μ))
  suffices he : (fun p : (Fin m → X) × (Fin n → X) => Fin.append p.1 p.2) =
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (m+n) => X) finSumFinEquiv) ∘
        (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n => X)).symm by
    rw [he]; exact h
  funext p i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
  rw [Function.comp_apply,MeasurableEquiv.piCongrLeft_apply_apply]
  cases j with
  | inl j => rw [finSumFinEquiv_apply_left,Fin.append_left]; rfl
  | inr j => rw [finSumFinEquiv_apply_right,Fin.append_right]; rfl

theorem append_ticks (m n : ℕ) :
    MeasurePreserving (fun p : List X × List X => p.1 ++ p.2)
      ((ticks μ m).prod (ticks μ n)) (ticks μ (m+n)) := by
  refine ⟨.of_discrete,?_⟩
  rw [← ((ofFn_ticks μ m).prod (ofFn_ticks μ n)).map_eq,Measure.map_map .of_discrete .of_discrete]
  have h := ((ofFn_ticks μ (m+n)).comp (fin_append μ m n)).map_eq
  simpa [Function.comp_def,List.ofFn_fin_append] using h

theorem split_ticks (m n : ℕ) :
    MeasurePreserving (fun w : List X => (w.take m,w.drop m))
      (ticks μ (m+n)) ((ticks μ m).prod (ticks μ n)) := by
  refine ⟨.of_discrete,?_⟩
  rw [← (append_ticks μ m n).map_eq,Measure.map_map .of_discrete .of_discrete]
  apply Eq.trans _ Measure.map_id
  apply Measure.map_congr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ticks_length μ m)] with p h
  change (List.take m (p.1++p.2),List.drop m (p.1++p.2)) = p
  rw [← h,List.take_left,List.drop_left]

theorem split_real (m n : ℕ) (A B : Set (List X)) :
    (ticks μ (m+n)).real {w | w.take m ∈ A ∧ w.drop m ∈ B} =
    (ticks μ m).real A * (ticks μ n).real B := by
  rw [← measureReal_prod_prod]
  exact (split_ticks μ m n).measureReal_preimage (s := A ×ˢ B)
    MeasurableSet.of_discrete.nullMeasurableSet

end
end KPZ.Witness
