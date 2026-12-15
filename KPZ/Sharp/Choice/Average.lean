module

public import KPZ.Sharp.Choice.Fees

@[expose] public section

namespace KPZ.Sharp.Choice

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Hull Panels Lower Output ProbabilityTheory

variable {g : Grid} {c : Setup} {b C A B J δ ζ : ℝ} {p : Primary g c b C}
  {ω η : Inputs} {i j : ℤ}

structure Upper (Λ : ℕ) (F : Inputs → ℝ) (z : ℝ) : Prop extends Regular Λ F where
  bound : (∫ ω, F ω ∂inputs Λ) ≤ z

variable {Λ : ℕ} {F G : Inputs → ℝ} {x y : ℝ}

theorem upper_small (h : Small Λ F x) : Upper Λ F x :=
  ⟨h.toRegular,(le_abs_self _).trans (abs_integral_le_integral_abs.trans h.bound)⟩

theorem Upper.add (h : Upper Λ F x) (k : Upper Λ G y) :
    Upper Λ (fun ω => F ω+G ω) (x+y) :=
  ⟨h.toRegular.add k.toRegular,by rw [integral_add h.int k.int]; exact add_le_add h.bound k.bound⟩

theorem Upper.mono (h : Upper Λ F x) (hu : x ≤ y) : Upper Λ F y :=
  ⟨h.toRegular,h.bound.trans hu⟩

theorem upper_const (Λ : ℕ) (x : ℝ) : Upper Λ (fun _ => x) x :=
  ⟨⟨measurable_const,integrable_const _⟩,by simp⟩

theorem upper_sum {ι : Type*} {S : Finset ι} {Z : ι → Inputs → ℝ}
    (h : ∀ i ∈ S, Upper Λ (Z i) x) :
    Upper Λ (fun ω => ∑ i ∈ S, Z i ω) (S.card*x) := by
  have hi := fun i hi => (h i hi).int
  refine ⟨⟨Finset.measurable_sum _ (fun i hi => (h i hi).meas),integrable_finsetSum S hi⟩,?_⟩
  rw [integral_finsetSum S hi,← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum fun i hi => (h i hi).bound

theorem upper_levy {E : Inputs → Prop} {S : Finset ℤ} {D : ℤ → Set Point}
    {T : Set Point} (he : Measurable E) (hu : ∀ i ∈ S, Uses (D i) (fun ω => E (later c i ω)))
    (hx : (inputs c.Λ).real {ω | E ω} ≤ x) (hy : 0 ≤ y) (hz : Upper c.Λ F y)
    (hv : Uses T F) (hd : ∀ i ∈ S, Disjoint (D i) T) :
    Upper c.Λ (levy c S E F) (S.card*(x*y)) := by
  apply upper_sum (Z := fun i ω => Panels.bit (E (later c i ω))*F ω)
  intro i hi
  have h₀ : Measurable (fun ω => E (later c i ω)) := he.comp (later_law c i).measurable
  have hm := bit_measurable (measurableSet_setOfPred.mpr h₀)
  have hind := (bit_uses (hu i hi)).independent hv hm hz.meas (hd i hi) c.Λ
  refine ⟨regular_bit_mul h₀ hz.toRegular,?_⟩
  have hmul := hind.integral_mul_eq_mul_integral hm.aestronglyMeasurable hz.meas.aestronglyMeasurable
  simp only [Pi.mul_apply] at hmul
  rw [hmul,
    later_mean c i (bit_measurable (measurableSet_setOfPred.mpr he)),
    integral_bit (measurableSet_setOfPred.mpr he)]
  exact (mul_le_mul_of_nonneg_left hz.bound measureReal_nonneg).trans
    (mul_le_mul_of_nonneg_right hx hy)

namespace Primary

variable (p : Primary g c b C) (A : ℝ)

theorem prob_nonneg : 0 ≤ p.prob A := measureReal_nonneg

include p in
theorem C_nonneg : 0 ≤ C :=
  (integral_nonneg fun _ => abs_nonneg _).trans p.small.bound

theorem neighbor_fee (hb : 0 ≤ B) :
    Upper c.Λ (levy c neighbors (p.flag A) (fun _ => B)) (neighbors.card*(p.prob A*B)) :=
  upper_levy (D := fun i => box c.f (slot c i) 1500) (T := ∅) (p.flag_measurable A)
    (fun i _ => slot_uses (p.flag_uses A) i) le_rfl hb (upper_const _ _)
    (fun _ _ _ => rfl) (fun _ _ => by simp)

theorem previous_fee :
    Upper c.Λ (levy c previous (p.flag A) p.Y) (previous.card*(p.prob A*C)) := by
  refine upper_levy (D := fun i => box c.f (slot c i) 1500) (p.flag_measurable A)
    (fun i _ => slot_uses (p.flag_uses A) i) le_rfl p.C_nonneg
    (upper_small p.small) p.localize ?_
  intro i hi
  obtain ⟨_,hu⟩ := Finset.mem_Icc.mp hi
  rw [← slot_zero c]
  exact slot_disjoint _ (by rw [lt_abs]; right; omega)

end Primary

end
end KPZ.Sharp.Choice
