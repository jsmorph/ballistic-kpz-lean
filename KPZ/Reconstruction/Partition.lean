module

public import KPZ.Reconstruction.Sheets

@[expose] public section

namespace KPZ.Reconstruction

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open Profiles KPZDirectedLandscape Intrinsic Drift Geodesics Set

variable {σ : LineLaw} {P Q : FieldLaw} {E : Finset ℝ} {s t u : ℝ}

def interior (E : Finset ℝ) (s t : ℝ) := E.filter fun u => s < u ∧ u < t

def edges (E : Finset ℝ) :=
  (E ×ˢ E).filter fun e => e.1 < e.2 ∧ interior E e.1 e.2 = ∅

theorem edge_mem (e : edges E) :
    (e.val.1 ∈ E ∧ e.val.2 ∈ E) ∧ e.val.1 < e.val.2 ∧ interior E e.val.1 e.val.2 = ∅ := by
  simpa only [edges,Finset.mem_filter,Finset.mem_product] using e.prop

theorem edge_lt (e : edges E) : e.val.1 < e.val.2 := (edge_mem e).2.1

theorem edge_gap (e : edges E) (hu : u ∈ E) (h₁ : e.val.1 < u) (h₂ : u < e.val.2) : False := by
  have h : u ∈ interior E e.val.1 e.val.2 := Finset.mem_filter.mpr ⟨hu,h₁,h₂⟩
  rw [(edge_mem e).2.2] at h
  exact Finset.notMem_empty _ h

theorem edge_disjoint (E : Finset ℝ) :
    Pairwise (fun i j : edges E => Disjoint (Ioo i.val.1 i.val.2) (Ioo j.val.1 j.val.2)) := by
  intro i j hij
  rw [Set.disjoint_left]
  rintro x ⟨h₁,h₂⟩ ⟨h₃,h₄⟩
  refine hij (Subtype.ext (Prod.ext ?_ ?_))
  · exact le_antisymm
      (le_of_not_gt fun h => edge_gap j (edge_mem i).1.1 h (h₁.trans h₄))
      (le_of_not_gt fun h => edge_gap i (edge_mem j).1.1 h (h₃.trans h₂))
  exact le_antisymm
    (le_of_not_gt fun h => edge_gap i (edge_mem j).1.2 (h₁.trans h₄) h)
    (le_of_not_gt fun h => edge_gap j (edge_mem i).1.2 (h₃.trans h₂) h)

abbrev Panels (E : Finset ℝ) := (e : edges E) → Sheet

def adjacent (E : Finset ℝ) (F : Passage) : Panels E :=
  fun e => sheet e.val.1 e.val.2 (edge_lt e) F

@[fun_prop] theorem measurable_adjacent (E : Finset ℝ) : Measurable (adjacent E) :=
  Measurable.of_eval fun e => measurable_sheet _ _ (edge_lt e)

theorem Agreement.adjacent_law (ha : Agreement σ P Q) (hp : Normalized σ P)
    (hq : Normalized σ Q) (hs : Flat.Growth σ) (E : Finset ℝ) :
    (P : Measure Passage).map (adjacent E) = (Q : Measure Passage).map (adjacent E) :=
  ha.sheets hp hq hs (s := fun e : edges E => e.val.1) (t := fun e => e.val.2)
    edge_lt (edge_disjoint E)

theorem shorter (h : u ∈ interior E s t) :
    (interior E s u).card < (interior E s t).card ∧
    (interior E u t).card < (interior E s t).card := by
  obtain ⟨_,hs,ht⟩ := Finset.mem_filter.mp h
  constructor
  · apply Finset.card_lt_card
    constructor
    · intro v hv
      obtain ⟨hv,h₁,h₂⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨hv,h₁,h₂.trans ht⟩
    intro he
    exact lt_irrefl _ (Finset.mem_filter.mp (he h)).2.2
  apply Finset.card_lt_card
  constructor
  · intro v hv
    obtain ⟨hv,h₁,h₂⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨hv,hs.trans h₁,h₂⟩
  intro he
  exact lt_irrefl _ (Finset.mem_filter.mp (he h)).2.1

end
end KPZ.Reconstruction
