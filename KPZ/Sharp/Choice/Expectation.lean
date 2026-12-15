module

public import KPZ.Sharp.Choice.Average

@[expose] public section

namespace KPZ.Sharp.Choice

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Hull Panels Lower Output ProbabilityTheory

variable {g : Grid} {c : Setup} {b C A B J δ ζ : ℝ} {p : Primary g c b C}
  {ω η : Inputs} {i j : ℤ}

def endBoxes (c : Setup) (i : ℤ) := box c.f (slot c i) 1500 ∪
  box c.f (slot c ((Output.width:ℤ)+i)) 1500

theorem ends_shift {F : Inputs → Prop} (h : Uses (ends c) F) (i : ℤ) :
    Uses (endBoxes c i) (fun ω => F (later c i ω)) := by
  intro ω η he
  apply h
  intro z hz
  apply he (z+slot c i)
  rcases hz with hl|hr
  · exact .inl ((box_slot _ _ _ _).mpr hl)
  right
  rw [slot_add]
  exact (box_shift _ _ _ _ _).mpr hr

theorem endBoxes_apart (c : Setup) (hi : i ∈ replacements) :
    Disjoint (endBoxes c i) (box c.f 0 1500) := by
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hi
  rw [endBoxes,Set.disjoint_union_left,← slot_zero c]
  exact ⟨slot_disjoint _ (by rw [lt_abs]; right; omega),
    slot_disjoint _ (by rw [lt_abs]; left; unfold Output.width; omega)⟩

namespace Plan

variable (l : Plan p A B J δ ζ)

theorem failure_fee :
    Upper c.Λ (levy c replacements l.fail p.Y) (replacements.card*(δ*C)) :=
  upper_levy (D := endBoxes c) l.measurable (fun i _ => ends_shift l.localized i)
    l.rare p.C_nonneg (upper_small p.small) p.localize (fun _ => endBoxes_apart c)

theorem alternative_fee :
    Upper c.Λ (fun ω => Panels.bit (p.flag A ω)*l.W (later c (-8000) ω)) (p.prob A*J) := by
  have hi := regular_bit_mul (p.flag_measurable A) (regular_later l.small.toRegular (-8000))
  have hm : Measurable (fun y : ℝ => Panels.bit (A < y)) :=
    bit_measurable (measurableSet_lt measurable_const measurable_id)
  have hind : IndepFun (fun ω => Panels.bit (p.flag A (later c 8000 ω))) l.W (inputs c.Λ) :=
    l.independent.comp hm measurable_id
  have he := bit_measurable (measurableSet_setOfPred.mpr (p.flag_measurable A))
  have hmul := hind.integral_mul_eq_mul_integral
    (he.comp (later_law c 8000).measurable).aestronglyMeasurable l.small.meas.aestronglyMeasurable
  simp only [Pi.mul_apply] at hmul
  refine ⟨hi,?_⟩
  rw [← later_mean c 8000 hi.meas]
  simp only [later_add,neg_add_cancel,later_zero]
  rw [hmul,later_mean c 8000 he,integral_bit (measurableSet_setOfPred.mpr (p.flag_measurable A))]
  exact mul_le_mul_of_nonneg_left (upper_small l.small).bound (p.prob_nonneg A)

theorem fee_mean (hb : 0 ≤ B) : Upper c.Λ l.fee
    (ζ + neighbors.card*(p.prob A*B) + previous.card*(p.prob A*C) +
      replacements.card*(δ*C) + p.prob A*J) :=
  ((((show Upper c.Λ l.X ζ from ⟨l.regular,l.mean⟩).add (p.neighbor_fee A hb)).add
    (p.previous_fee A)).add l.failure_fee).add l.alternative_fee

include l in
theorem obstruction (hs : NoSaving c batch) (hb : 0 ≤ B) :
    (1:ℝ)/3 ≤ batch * (ζ + neighbors.card*(p.prob A*B) + previous.card*(p.prob A*C) +
      replacements.card*(δ*C) + p.prob A*J) := by
  have hh := l.fee_mean hb
  have hm := (hs (p.route A).rule).trans ((p.route A).mean_le hh.toRegular (l.cheap hb))
  have he := hm.trans (mul_le_mul_of_nonneg_left hh.bound
    (mul_nonneg (Nat.cast_nonneg _) c.positive.le))
  rw [← mul_le_mul_iff_right₀ c.positive]
  linarith only [he]

end Plan

end
end KPZ.Sharp.Choice
