module

public import KPZ.Fields.Monge

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration

variable {m : ℕ} {i j x y : ℤ} {U : Finset ℤ} {Q : ℤ → ℤ → ℝ} {E F d e : ℝ}

def MongeOn (Q : ℤ → ℤ → ℝ) (U : Finset ℤ) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ∀ d ∈ U, a ≤ b → c ≤ d →
    Q a c + Q b d ≤ Q a d + Q b c

theorem MongeOn.transpose (h : MongeOn Q U) : MongeOn (fun a b => Q b a) U := by
  intro a ha b hb c hc d hd hab hcd
  simpa only [add_comm] using h c hc d hd a ha b hb hcd hab

def corners (m : ℕ) (i : ℤ) : Finset ℤ := {i*m, i*m + m - 1}

theorem corners_subset (hm : 0 < m) (i : ℤ) : corners m i ⊆ cell m i := by
  intro x hx
  simp only [corners,Finset.mem_insert,Finset.mem_singleton] at hx
  simp only [cell,Finset.mem_Ico]
  omega

def SmallOn (Q : ℤ → ℤ → ℝ) (S : Finset ℤ) (E : ℝ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, |Q a b| ≤ E

theorem SmallOn.transpose {S : Finset ℤ} (h : SmallOn Q S E) :
    SmallOn (fun a b => Q b a) S E := fun _ ha _ hb => h _ hb _ ha

theorem MongeOn.slide (h : MongeOn Q U) (hs : cell m i ⊆ U) (hb : SmallOn Q (cell m i) E)
    (hx : x ∈ cell m i) (hy : y ∈ U) (hc : ∀ a ∈ corners m i, |Q a y - d| ≤ e) :
    |Q x y - d| ≤ e + 2*E := by
  let l := i*(m : ℤ)
  let r := i*(m : ℤ) + m - 1
  have hl : l ∈ corners m i := Finset.mem_insert_self _ _
  have hr : r ∈ corners m i := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have h₀ := Finset.mem_Ico.mp hx
  have hm : 0 < m := by omega
  have hlx : l ≤ x := h₀.1
  have hxr : x ≤ r := by unfold r; omega
  have hL := corners_subset hm i hl
  have hR := corners_subset hm i hr
  have h₁ := abs_le.mp (hc l hl)
  have h₂ := abs_le.mp (hc r hr)
  have h₃ := abs_le.mp (hb _ hx _ hx)
  have h₄ := abs_le.mp (hb _ hL _ hx)
  have h₅ := abs_le.mp (hb _ hR _ hx)
  rw [abs_le]
  rcases le_total x y with hxy|hyx
  · have h₆ := h _ (hs hL) _ (hs hx) _ (hs hx) _ hy hlx hxy
    have h₇ := h _ (hs hx) _ (hs hR) _ (hs hx) _ hy hxr hxy
    constructor <;> linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇]
  · have h₆ := h _ (hs hL) _ (hs hx) _ hy _ (hs hx) hlx hyx
    have h₇ := h _ (hs hx) _ (hs hR) _ hy _ (hs hx) hxr hyx
    constructor <;> linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇]

/-- The four corner values and the two diagonal blocks control the entire rectangle. -/
theorem MongeOn.rectangle (h : MongeOn Q (cell m i ∪ cell m j))
    (hE : SmallOn Q (cell m i) E) (hF : SmallOn Q (cell m j) F)
    (hx : x ∈ cell m i) (hy : y ∈ cell m j)
    (hc : ∀ a ∈ corners m i, ∀ b ∈ corners m j, |Q a b - d| ≤ e) :
    |Q x y - d| ≤ e + 2*F + 2*E := by
  apply h.slide Finset.subset_union_left hE hx (Finset.mem_union_right _ hy)
  intro a ha
  have h₀ := Finset.mem_Ico.mp hx
  have hm : 0 < m := by omega
  exact h.transpose.slide Finset.subset_union_right hF.transpose hy
    (Finset.mem_union_left _ (corners_subset hm _ ha)) (hc a ha)

theorem Q0_monge_on {t : ℝ≥0} {ω : Slice} (hc : Consistent ω)
    (hd : ∀ x, FiniteDepth ω x)
    (hr : ∀ x ∈ U, ∀ y ∈ U, passageScore x y ω ≠ ⊥) :
    MongeOn (fun x y => Q0 t x y ω) U := by
  intro a ha b hb c h₁ d h₂ hab hcd
  exact Q0_monge hc hd hab hcd (hr _ ha _ h₂) (hr _ hb _ h₁) t

end
end KPZ.Fields
