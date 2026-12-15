module

public import KPZ.Sharp.Choice.Cover

@[expose] public section

namespace KPZ.Sharp.Choice

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Hull Panels Lower Output ProbabilityTheory

variable {g : Grid} {c : Setup} {b C A B J δ ζ : ℝ} {p : Primary g c b C}
  {ω η : Inputs} {i j : ℤ}

def levy (c : Setup) (S : Finset ℤ) (E : Inputs → Prop) (Z : Inputs → ℝ) (ω : Inputs) :=
  ∑ j ∈ S, Panels.bit (E (later c j ω))*Z ω

variable {S : Finset ℤ} {E : Inputs → Prop} {Z : Inputs → ℝ}

theorem levy_nonneg (hz : 0 ≤ Z ω) : 0 ≤ levy c S E Z ω :=
  Finset.sum_nonneg (fun _ _ => mul_nonneg (bit_nonneg _) hz)

theorem levy_ge (hz : 0 ≤ Z ω) (h : ∃ j ∈ S, E (later c j ω)) :
    Z ω ≤ levy c S E Z ω := by
  obtain ⟨j,hj,he⟩ := h
  apply le_trans _ (Finset.single_le_sum
    (f := fun j => Panels.bit (E (later c j ω))*Z ω)
    (fun _ _ => mul_nonneg (bit_nonneg _) hz) hj)
  rw [bit_true he,one_mul]

namespace Plan

variable (l : Plan p A B J δ ζ)

def fee (ω : Inputs) := l.X ω + levy c neighbors (p.flag A) (fun _ => B) ω +
    levy c previous (p.flag A) p.Y ω + levy c replacements l.fail p.Y ω +
    Panels.bit (p.flag A ω)*l.W (later c (-8000) ω)

theorem near_flag (hb : 0 ≤ B) (hs : ∃ j ∈ neighbors, p.flag A (later c j ω)) :
    0 ≤ l.X ω + levy c neighbors (p.flag A) (fun _ => B) ω := by
  have hh : B ≤ levy c neighbors (p.flag A) (fun _ => B) ω := levy_ge (Z := fun _ => B) hb hs
  linarith only [hh,l.low ω]

theorem base_le (hb : 0 ≤ B) (ω : Inputs) : l.X ω ≤ l.fee ω := by
  unfold fee
  exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
    (le_add_of_le_of_nonneg (le_add_of_nonneg_right (levy_nonneg hb))
      (levy_nonneg (p.nonneg _))) (levy_nonneg (p.nonneg _)))
    (mul_nonneg (bit_nonneg _) (l.nonneg _))

theorem fee_covers (hb : 0 ≤ B) (hs : ∃ j ∈ neighbors, p.flag A (later c j ω)) :
    levy c previous (p.flag A) p.Y ω + levy c replacements l.fail p.Y ω +
      Panels.bit (p.flag A ω)*l.W (later c (-8000) ω) ≤ l.fee ω := by
  unfold fee
  exact add_le_add_left (add_le_add_left (le_add_of_nonneg_left (l.near_flag hb hs)) _) _

theorem retained_single (hb : 0 ≤ B) (ha : (p.groups A).active ω)
    (hr : p.start A ω → l.fail ω) (hi : 0 ≤ i) (hi' : i < ((p.groups A).size ω:ℤ)) :
    Spend g c b (later c i ω) (p.m (later c i ω)) (slotMark c p.m 1 (later c i ω))
      (l.fee (later c i ω)) := by
  by_cases h : p.flag A (later c i ω)
  · apply (p.ordinary _).mono
    have h₀ : (0:ℤ) ∈ neighbors := Finset.mem_Icc.mpr ⟨by decide,by decide⟩
    refine le_trans ?_ (l.fee_covers hb ⟨0,h₀,by rw [later_zero]; exact h⟩)
    apply le_add_of_le_of_nonneg _ (mul_nonneg (bit_nonneg _) (l.nonneg _))
    rcases l.retained ha hr hi hi' h with h₁|h₂
    · exact le_add_of_le_of_nonneg (levy_ge (p.nonneg _) h₁) (levy_nonneg (p.nonneg _))
    exact le_add_of_nonneg_of_le (levy_nonneg (p.nonneg _)) (levy_ge (p.nonneg _) h₂)
  exact (l.usual _ (le_of_not_gt h)).mono (l.base_le hb _)

theorem retained_cost (hb : 0 ≤ B) (ha : (p.groups A).active ω)
    (hr : p.start A ω → l.fail ω) :
    Spend g c b ω (p.m ω) (slotMark c p.m ((p.groups A).size ω) ω)
      (∑ i ∈ Finset.range ((p.groups A).size ω), l.fee (later c i ω)) := by
  apply Spend.chain _ _ (p.ordinary _).starts
  intro i hi
  exact l.retained_single hb ha hr (by omega) (by omega)

theorem detour_cost (hb : 0 ≤ B) (hs : p.start A ω) :
    l.W ω ≤ ∑ i ∈ Finset.range Output.width, l.fee (later c i ω) := by
  have hh (i : ℕ) (hi : i ∈ Finset.range Output.width) :
      Panels.bit (p.flag A (later c i ω))*l.W (later c (-8000) (later c i ω)) ≤
        l.fee (later c i ω) := by
    rw [Finset.mem_range,Output.width] at hi
    have ht : 8000-(i:ℤ) ∈ neighbors := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    apply le_trans _ (l.fee_covers hb ⟨_,ht,by rw [later_add,sub_add_cancel]; exact hs.1⟩)
    exact le_add_of_nonneg_left (add_nonneg (levy_nonneg (p.nonneg _)) (levy_nonneg (p.nonneg _)))
  have hx : 8000 ∈ Finset.range Output.width := Finset.mem_range.mpr (by decide)
  apply le_trans _ (Finset.single_le_sum (f := fun i : ℕ => l.fee (later c i ω))
    (fun i hi => (mul_nonneg (bit_nonneg _) (l.nonneg _)).trans (hh i hi)) hx)
  apply le_trans _ (hh 8000 hx)
  rw [show ((8000:ℕ):ℤ) = 8000 by rfl,bit_true hs.1,later_add,neg_add_cancel,later_zero,one_mul]

theorem cheap (hb : 0 ≤ B) : (p.route A).Cheap l.fee := by
  refine ae_of_all _ fun ω ha ε he => ?_
  change Spend g c b ω (p.m ω) (slotMark c p.m ((p.groups A).size ω) ω)
    ((∑ i ∈ Finset.range ((p.groups A).size ω), l.fee (later c i ω))+ε)
  by_cases hr : p.start A ω → l.fail ω
  · exact (l.retained_cost hb ha hr).mono (le_add_of_nonneg_right he.le)
  push Not at hr
  have ht : (p.groups A).size ω = Output.width := ite_eq_left hr.1
  rw [ht]
  exact (l.detour ω hr.2).mono (le_add_of_le_of_nonneg (l.detour_cost hb hr.1) he.le)

end Plan

end
end KPZ.Sharp.Choice
