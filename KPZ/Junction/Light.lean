module

public import KPZ.Junction.Selection

@[expose] public section

namespace KPZ.Junction

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local

def radius (P : ℕ) := 15500 + (P+107)

def lightBound (P : ℕ) : ℝ := 3^32 + 2*(3*totalBound P)^32

theorem lightBound_pos (P : ℕ) : 0 < lightBound P := by
  unfold lightBound
  positivity

namespace Setup

variable (c : Setup)

def light (P : ℕ) (z : Point) (ω : Inputs) := 1 + c.low false z P ω + c.low true z P ω

theorem selected_translate (s : Bool) (z b : Point) (P : ℕ) (ω : Inputs) :
    c.selected s (z+b) P ω = c.selected s z P (shift (c.base b) ω) + b := by
  simp only [selected,pick,candidate,offset_translate,c.total_translate]

theorem selected_reflect (s : Bool) (z : Point) (P : ℕ) (ω : Inputs) :
    c.selected (!s) (mirror z) P (flip ω) = mirror (c.selected s z P ω) := by
  simp only [selected,pick,candidate,offset_reflect,c.total_reflect]

theorem selected_time (s : Bool) (z : Point) (P : ℕ) (ω : Inputs) :
    (c.selected s z P ω).1 = z.1 := offset_time _ _ _

theorem selected_space (s : Bool) (z : Point) (P : ℕ) (ω : Inputs) :
    |(c.selected s z P ω).2-z.2| ≤ 15500 := offset_space _ _ _

theorem selected_near (s : Bool) (z : Point) (P : ℕ) (ω : Inputs) :
    c.base (c.selected s z P ω) ∈ box c.f (c.base z) 15500 := c.base_offset _ _ _

theorem low_reflect (s : Bool) (z : Point) (P : ℕ) (ω : Inputs) :
    c.low (!s) (mirror z) P (flip ω) = c.low s z P ω := by
  rw [low,low,c.selected_reflect,c.total_reflect]

theorem light_reflect (P : ℕ) (z : Point) (ω : Inputs) :
    c.light P (mirror z) (flip ω) = c.light P z ω := by
  have h₁ := c.low_reflect true z P ω
  have h₂ := c.low_reflect false z P ω
  simp only [Bool.not_true,Bool.not_false] at h₁ h₂
  rw [light,light,h₁,h₂,add_right_comm]

theorem light_translate (P : ℕ) (z b : Point) (ω : Inputs) :
    c.light P (z+b) ω = c.light P z (shift (c.base b) ω) := by
  simp only [light,low,c.selected_translate,c.total_translate]

theorem low_nonneg (s : Bool) (z : Point) (P : ℕ) (ω : Inputs) :
    0 ≤ c.low s z P ω := c.total_nonneg _ _ _ _

theorem low_le_light (s : Bool) (z : Point) (P : ℕ) (ω : Inputs) :
    c.total s (c.selected s z P ω) P ω ≤ c.light P z ω := by
  change c.low s z P ω ≤ _
  rw [light]
  cases s <;> linarith [c.low_nonneg false z P ω,c.low_nonneg true z P ω]

theorem light_lower (P : ℕ) (z : Point) (ω : Inputs) : 1 ≤ c.light P z ω :=
  le_add_of_le_of_nonneg (le_add_of_nonneg_right (c.low_nonneg _ _ _ _))
    (c.low_nonneg _ _ _ _)

theorem light_nonneg (P : ℕ) (z : Point) (ω : Inputs) : 0 ≤ c.light P z ω :=
  zero_le_one.trans (c.light_lower P z ω)

theorem light_bounded (P : ℕ) : ∃ M : ℝ, ∀ z ω, c.light P z ω ≤ M := by
  obtain ⟨M,hM⟩ := c.total_bounded P
  exact ⟨1+M+M,fun _ _ => add_le_add (add_le_add le_rfl (hM _ _ _)) (hM _ _ _)⟩

theorem light_measurable (P : ℕ) (z : Point) : Measurable (c.light P z) :=
  (measurable_const.add (c.low_measurable _ _ _)).add (c.low_measurable _ _ _)

theorem candidate_uses (s : Bool) (z : Point) (P : ℕ) (i : Fin 32) :
    Uses (box c.f (c.base z) (radius P)) (c.candidate s z P i) :=
  (c.total_uses _ _ _).mono fun _ hp =>
    box_add (c.base_offset s z i) (region_subset_box _ c.drift.le _ _ hp)

theorem pick_uses (s : Bool) (z : Point) (P : ℕ) :
    Uses (box c.f (c.base z) (radius P)) (c.pick s z P) :=
  fun ω η he => congrArg least (funext fun i => c.candidate_uses s z P i ω η he)

theorem selected_uses (s : Bool) (z : Point) (P : ℕ) :
    Uses (box c.f (c.base z) (radius P)) (c.selected s z P) :=
  (c.pick_uses s z P).comp (offset s z)

theorem low_uses (s : Bool) (z : Point) (P : ℕ) :
    Uses (box c.f (c.base z) (radius P)) (c.low s z P) := by
  intro ω η he
  change c.candidate s z P (c.pick s z P ω) ω = c.candidate s z P (c.pick s z P η) η
  rw [c.pick_uses _ _ _ ω η he,c.candidate_uses _ _ _ _ ω η he]

theorem light_uses (P : ℕ) (z : Point) :
    Uses (box c.f (c.base z) (radius P)) (c.light P z) := by
  intro ω η he
  rw [light,light,c.low_uses false z P ω η he,c.low_uses true z P ω η he]

theorem light_range (P : ℕ) :
    Lattice.RangeBound (inputs c.Λ) (c.light P) (2*radius P) :=
  c.field_range (c.light_uses P) (c.light_measurable P)

theorem light_tail (P : ℕ) (z : Point) {u : ℝ} (hu : 0 < u) :
    (inputs c.Λ).real {ω | u ≤ c.light P z ω} ≤ lightBound P/u^32 := by
  rcases le_or_gt u 3 with h|h
  · apply measureReal_le_one.trans
    rw [one_le_div (by positivity)]
    exact (pow_le_pow_left₀ hu.le h 32).trans (le_add_of_nonneg_right (by positivity))
  have he : {ω | u ≤ c.light P z ω} ⊆
      {ω | u/3 ≤ c.low false z P ω} ∪ {ω | u/3 ≤ c.low true z P ω} := by
    intro ω hw
    simp only [Set.mem_union,Set.mem_ofPred_eq,light] at hw ⊢
    by_contra! hh
    linarith
  have ht := (measureReal_mono he (μ := inputs c.Λ)).trans (measureReal_union_le _ _)
  apply (ht.trans (add_le_add (c.low_tail false z P (by positivity))
    (c.low_tail true z P (by positivity)))).trans
  rw [← two_mul,div_div_eq_mul_div,div_pow,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold lightBound
  rw [mul_comm (totalBound P) 3]
  exact le_add_of_nonneg_left (by positivity)

end Setup

end
end KPZ.Junction
