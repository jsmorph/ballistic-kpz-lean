module

public import KPZ.Delay.Probability
public import KPZ.Grid

@[expose] public section

namespace KPZ.Delay

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open scoped Witness

variable {M U H L : ℕ} {d j : ℤ} {p q r : History} {i : Bool} {b : ℝ}

open Classical in
def bit (P : Prop) : ℝ := if P then 1 else 0

theorem bit_integral {X : Type} [MeasurableSpace X] [DiscreteMeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (f : X → Prop) :
    (∫ x, bit (f x) ∂μ) = μ.real {x | f x} := by
  have he : (fun x => bit (f x)) = {x | f x}.indicator (fun _ => (1:ℝ)) := by
    ext x
    by_cases h : f x <;> simp [bit,Set.indicator,h]
  rw [he,integral_indicator MeasurableSet.of_discrete,setIntegral_const,smul_eq_mul,mul_one]

theorem bit_abs (P : Prop) : |bit P| ≤ 1 := by simp [bit]; split <;> norm_num

theorem bit_integrable {X : Type} [MeasurableSpace X] [DiscreteMeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (f : X → Prop) : Integrable (fun x => bit (f x)) μ :=
  .of_bound Measurable.of_discrete.aestronglyMeasurable 1 (Eventually.of_forall fun _ => by
    rw [Real.norm_eq_abs]; exact bit_abs _)

theorem telescope {B : Box} {G : History → History → ℝ} {ε C : ℝ}
    (hG : ∀ p q, |G p q| ≤ C)
    (h : ∀ p q, (∫ x, G (p ++ x) q - G p (x ++ q) ∂historyLaw B 1) ≤ ε)
    (n : ℕ) (p q : History) :
    (∫ x, G (p ++ x) q - G p (x ++ q) ∂historyLaw B n) ≤ n*ε := by
  induction n generalizing p q with
  | zero => simp [historyLaw_zero]
  | succ n ih =>
    let μ := historyLaw B 1
    let ν := historyLaw B n
    let A := fun x : History × History => G ((p ++ x.1) ++ x.2) q - G (p ++ x.1) (x.2 ++ q)
    let D := fun x : History × History => G (p ++ x.1) (x.2 ++ q) - G p (x.1 ++ (x.2 ++ q))
    have hi (f g : History × History → History) :
        Integrable (fun x => G (f x) (g x)) (μ.prod ν) :=
      .of_bound Measurable.of_discrete.aestronglyMeasurable C (Eventually.of_forall fun _ => by
        rw [Real.norm_eq_abs]; exact hG _ _)
    have hA : Integrable A (μ.prod ν) := (hi _ _).sub (hi _ _)
    have hD : Integrable D (μ.prod ν) := (hi _ _).sub (hi _ _)
    have ha : (∫ x, A x ∂μ.prod ν) ≤ n*ε := by
      rw [integral_prod _ hA]
      exact (integral_mono hA.integral_prod_left (integrable_const (n*ε))
        (fun x => ih (p ++ x) q)).trans_eq (by simp)
    have hd : (∫ x, D x ∂μ.prod ν) ≤ ε := by
      rw [integral_prod_symm _ hD]
      exact (integral_mono hD.integral_prod_right (integrable_const ε)
        (fun y => h p (y ++ q))).trans_eq (by simp)
    rw [Nat.cast_succ,add_comm (n:ℝ≥0),← (append_historyLaw B 1 n).map_eq,
      integral_map (append_historyLaw B 1 n).measurable.aemeasurable
        Measurable.of_discrete.aestronglyMeasurable]
    have he : (fun x : History × History => G (p ++ (x.1 ++ x.2)) q -
        G p ((x.1 ++ x.2) ++ q)) = fun x => A x + D x := by
      ext x
      simp only [A,D,List.append_assoc]
      ring
    rw [he,integral_add hA hD]
    push_cast
    linarith

end
end KPZ.Delay
