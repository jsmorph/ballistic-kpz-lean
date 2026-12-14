module

public import KPZ.Penalty.Planar
public import KPZ.Penalty.Symmetry
public import KPZ.Penalty.Bits
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section

namespace KPZ.Penalty

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open ProbabilityTheory

abbrev Point := ℤ × ℤ

def world (Λ : ℕ) : Measure Environment :=
  Measure.infinitePi (fun _ : ℤ => layer Λ)

instance (Λ : ℕ) : IsProbabilityMeasure (world Λ) := by
  unfold world
  infer_instance

theorem world_window (Λ : ℕ) (j : ℤ) (n : ℕ) :
    MeasurePreserving (fun z => window z j n) (world Λ) (law Λ n) := by
  refine ⟨Measurable.of_eval fun i => measurable_pi_apply _,?_⟩
  have hi : Function.Injective (fun i : Fin n => j + (i.val:ℤ)) := by
    intro i k h
    simp only at h
    omega
  rw [world,law,← Measure.infinitePi_eq_pi]
  exact Measure.map_infinitePi_infinitePi_of_inj hi

theorem world_layer (Λ : ℕ) (j : ℤ) :
    MeasurePreserving (fun z : Environment => z j) (world Λ) (layer Λ) :=
  measurePreserving_eval_infinitePi (fun _ => layer Λ) j

theorem world_layers (Λ : ℕ) :
    iIndepFun (fun j (z : Environment) => z j) (world Λ) :=
  iIndepFun_infinitePi (P := fun _ : ℤ => layer Λ) (X := fun _ y => y)
    (fun _ => measurable_id)

theorem world_independent (Λ : ℕ) :
    iIndepFun (fun a : Point => fun z : Environment => z a.1 a.2) (world Λ) := by
  apply iIndepFun_uncurry' (X := fun j x (z : Environment) => z j x)
    (fun _ _ => by fun_prop) (world_layers Λ)
  intro j
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop),(world_layer Λ j).map_eq]
  have hi := (layer_independent Λ).map_fun_eq_infinitePi_map (fun _ => by fun_prop)
  rw [show (fun (y : Layer) (x : ℤ) => y x) = id by rfl,Measure.map_id] at hi
  rw [hi]
  congr 1
  funext x
  rw [← (world_layer Λ j).map_eq,Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

def permuteWorld (e g : ℤ ≃ ℤ) : Environment ≃ₜ Environment where
  toFun z j x := z (e j) (g x)
  invFun z j x := z (e.symm j) (g.symm x)
  left_inv z := by funext j x; simp
  right_inv z := by funext j x; simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem permuteWorld_law (Λ : ℕ) (e g : ℤ ≃ ℤ) :
    MeasurePreserving (permuteWorld e g) (world Λ) (world Λ) := by
  let t := fun (z : Environment) j => z (e j)
  let u := fun (z : Environment) j => z j ∘ g
  have ht : MeasurePreserving t (world Λ) (world Λ) :=
    ⟨by unfold t; fun_prop,Measure.map_infinitePi_infinitePi_of_inj e.injective⟩
  have hu : MeasurePreserving u (world Λ) (world Λ) := by
    refine ⟨Measurable.of_eval fun j => (relabel_layer Λ g).measurable.comp
      (measurable_pi_apply j),?_⟩
    have hm := Measure.infinitePi_map_pi (fun _ : ℤ => layer Λ)
      (f := fun _ y => y ∘ g) (fun _ => (relabel_layer Λ g).measurable)
    simp only [(relabel_layer Λ g).map_eq] at hm
    exact hm
  exact hu.comp ht

def translate (a : Point) := permuteWorld (Equiv.addRight a.1) (Equiv.addRight a.2)
def reflect := permuteWorld (Equiv.refl ℤ) (Equiv.neg ℤ)
def mirror (a : Point) : Point := (a.1,-a.2)

theorem translate_law (Λ : ℕ) (a : Point) :
    MeasurePreserving (translate a) (world Λ) (world Λ) :=
  permuteWorld_law _ _ _

theorem reflect_law (Λ : ℕ) : MeasurePreserving reflect (world Λ) (world Λ) :=
  permuteWorld_law _ _ _

theorem window_translate (a : Point) (z : Environment) (j : ℤ) (n : ℕ) :
    window (translate a z) j n =
      reindex (Equiv.addRight a.2) (window z (j+a.1) n) := by
  funext i
  change z (j+i.val+a.1) ∘ _ = z (j+a.1+i.val) ∘ _
  rw [add_right_comm]

theorem window_reflect (z : Environment) (j : ℤ) (n : ℕ) :
    window (reflect z) j n = reindex (Equiv.neg ℤ) (window z j n) := rfl

end
end KPZ.Penalty
