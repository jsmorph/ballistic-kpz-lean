module

public import KPZ.Sharp.EdgeShift

@[expose] public section

namespace KPZ.Sharp

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Tests Hull Panels Lower

def roll (g : Grid) (c : Setup) (i k : ℤ) (A B : ℝ) (a : Fin g.rows) (ω : Inputs) :=
  edge g c i (k+a) A B (Road.shift (move g c a) ω)

def field (g : Grid) (c : Setup) (i k : ℤ) (A B : ℝ) (ω : Inputs) :=
  (∑ a, roll g c i k A B a ω) / g.rows

def mean (g : Grid) (c : Setup) (A B : ℝ) :=
  (∑ a : Fin g.rows, ∫ ω, edge g c 0 a A B ω ∂inputs c.Λ) / g.rows

variable {g : Grid} {c : Setup} {A B : ℝ}

theorem shifted_integral {F : Inputs → ℝ} (h : Measurable F) (Λ : ℕ) (p : Point) :
    ∫ ω, F (Road.shift p ω) ∂inputs Λ = ∫ ω, F ω ∂inputs Λ := by
  rw [← integral_map (shift_law Λ p).measurable.aemeasurable h.aestronglyMeasurable,
    (shift_law Λ p).map_eq]

theorem edge_abs (ha : 0 ≤ A) (hb : 0 ≤ B) (g : Grid) (c : Setup) (i k : ℤ) (ω : Inputs) :
    |edge g c i k A B ω| ≤ A+B := by
  rw [abs_le]; constructor <;> linarith only [ha,hb,edge_le g c i k A B ω,
    edge_lower ha hb g c i k ω]

theorem edge_integrable (ha : 0 ≤ A) (hb : 0 ≤ B) (g : Grid) (c : Setup) (i k : ℤ) :
    Integrable (edge g c i k A B) (inputs c.Λ) :=
  Integrable.of_bound (edge_measurable _ _ _ _ _ _).aestronglyMeasurable (A+B)
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact edge_abs ha hb _ _ _ _ _)

theorem roll_measurable (g : Grid) (c : Setup) (i k : ℤ) (A B : ℝ) (a : Fin g.rows) :
    Measurable (roll g c i k A B a) :=
  (edge_measurable _ _ _ _ _ _).comp (shift_law c.Λ _).measurable

theorem roll_integrable (ha : 0 ≤ A) (hb : 0 ≤ B) (g : Grid) (c : Setup) (i k : ℤ)
    (a : Fin g.rows) : Integrable (roll g c i k A B a) (inputs c.Λ) :=
  Integrable.of_bound (roll_measurable _ _ _ _ _ _ _).aestronglyMeasurable (A+B)
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact edge_abs ha hb _ _ _ _ _)

theorem roll_mean (g : Grid) (c : Setup) (i k : ℤ) (A B : ℝ) (a : Fin g.rows) :
    ∫ ω, roll g c i k A B a ω ∂inputs c.Λ =
      ∫ ω, edge g c 0 (a + phase g i k).val A B ω ∂inputs c.Λ := by
  unfold roll
  rw [shifted_integral (edge_measurable _ _ _ _ _ _)]
  simp_rw [edge_phase g c i (k+a),phase_add]
  exact shifted_integral (edge_measurable _ _ _ _ _ _) _ _

theorem field_abs (ha : 0 ≤ A) (hb : 0 ≤ B) (g : Grid) (c : Setup) (i k : ℤ) (ω : Inputs) :
    |field g c i k A B ω| ≤ A+B := by
  rw [field,abs_div,abs_of_nonneg (Nat.cast_nonneg g.rows : 0 ≤ (g.rows:ℝ)),
    div_le_iff₀ (Nat.cast_pos.mpr g.rows_pos)]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (g := fun _ => A+B) (fun a _ => edge_abs ha hb _ _ _ _ _)).trans
  simp [mul_comm,add_mul]

theorem field_measurable (g : Grid) (c : Setup) (i k : ℤ) (A B : ℝ) :
    Measurable (field g c i k A B) :=
  (Finset.measurable_fun_sum _ (fun a _ => roll_measurable g c i k A B a)).div_const _

theorem field_mean (ha : 0 ≤ A) (hb : 0 ≤ B) (g : Grid) (c : Setup) (i k : ℤ) :
    ∫ ω, field g c i k A B ω ∂inputs c.Λ = mean g c A B := by
  let : NeZero g.rows := ⟨g.rows_pos.ne'⟩
  rw [mean]
  unfold field
  rw [integral_div,integral_finsetSum _ (fun a _ => roll_integrable ha hb _ _ _ _ _)]
  simp_rw [roll_mean]
  exact congrArg (· / (g.rows:ℝ)) (Equiv.sum_comp (Equiv.addRight (phase g i k))
    (fun a => ∫ ω, edge g c 0 a.val A B ω ∂inputs c.Λ))

end
end KPZ.Sharp
