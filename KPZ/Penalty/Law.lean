module

public import KPZ.Penalty.Basic
public import KPZ.Grid

@[expose] public section

namespace KPZ.Penalty

open MeasureTheory Filter ProbabilityTheory
open scoped NNReal
noncomputable section

def bits (ω : Slice) : Layer := fun x => !(ω {x}).isEmpty

@[fun_prop] theorem measurable_bits : Measurable bits :=
  Measurable.of_eval fun x =>
    (Measurable.of_discrete (f := fun r : History => !r.isEmpty)).comp (measurable_pi_apply {x})

def layer (Λ : ℕ) := (clocks (tau Λ)).map bits

def law (Λ n : ℕ) : Measure (Block n) := Measure.pi (fun _ => layer Λ)

theorem bits_layer (Λ : ℕ) : MeasurePreserving bits (clocks (tau Λ)) (layer Λ) :=
  ⟨measurable_bits,rfl⟩

instance (Λ : ℕ) : IsProbabilityMeasure (layer Λ) :=
  (Measure.isProbabilityMeasure_map_iff measurable_bits.aemeasurable).mpr inferInstance

instance (Λ n : ℕ) : IsProbabilityMeasure (law Λ n) := by
  unfold law
  infer_instance

theorem bits_law (Λ n : ℕ) : MeasurePreserving (fun ω i => bits (ω i))
    (grid (tau Λ) n) (law Λ n) :=
  measurePreserving_pi _ _ fun _ => bits_layer Λ

theorem bits_relabel (e : ℤ ≃ ℤ) (ω : Slice) : bits (relabel e ω) = bits ω ∘ e := by
  funext x
  simp [bits,relabel,boxes]

theorem relabel_layer (Λ : ℕ) (e : ℤ ≃ ℤ) :
    MeasurePreserving (fun z : Layer => z ∘ e) (layer Λ) (layer Λ) := by
  have hm : Measurable (fun z : Layer => z ∘ e) :=
    Measurable.of_eval fun i => measurable_pi_apply (e i)
  refine ⟨hm,?_⟩
  rw [← (bits_layer Λ).map_eq,Measure.map_map hm measurable_bits]
  simpa only [Function.comp_def,bits_relabel,layer] using
    ((bits_layer Λ).comp (relabel_clocks e (tau Λ))).map_eq

theorem append_law (Λ m n : ℕ) :
    MeasurePreserving (fun p : Block m × Block n => Fin.append p.1 p.2)
      ((law Λ m).prod (law Λ n)) (law Λ (m+n)) :=
  Witness.fin_append (layer Λ) m n

end
end KPZ.Penalty
