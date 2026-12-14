module

public import KPZ.Comparison.Segment
public import Mathlib.Data.List.Sort
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

namespace KPZ.Comparison

open Penalty MeasureTheory
noncomputable section

def Chain (n : ℕ) (l : List Point) : Prop :=
  (∀ y ∈ l, y ∈ Finset.Icc (0,0) ((n:ℤ),(n:ℤ))) ∧
    l.Pairwise (fun x y => x.1 ≤ y.1 ∧ x.2 ≤ y.2 ∧ x ≠ y)

def upRight (n : ℕ) (f : Point → ℝ) :=
  ⨆ l : {l // Chain n l}, (l.val.map f).sum

variable {n : ℕ} {l : List Point}

theorem Chain.nodup (h : Chain n l) : l.Nodup :=
  List.Pairwise.imp (fun h => h.2.2) h.2

theorem finite_lists (S : Finset Point) (P : List Point → Prop)
    (h₁ : ∀ l, P l → ∀ y ∈ l, y ∈ S) (h₂ : ∀ l, P l → l.Pairwise (fun x y => x.1 ≤ y.1 ∧ x.2 ≤ y.2 ∧ x ≠ y)) :
    Finite {l // P l} := by
  let g : {l // P l} → ↥(S.powerset) := fun x =>
    ⟨x.val.toFinset,Finset.mem_powerset.mpr fun y hy => h₁ _ x.prop y (List.mem_toFinset.mp hy)⟩
  apply Finite.of_injective g
  intro x y he
  have hx := h₂ _ x.prop
  have hy := h₂ _ y.prop
  have h := List.perm_of_nodup_nodup_toFinset_eq (hx.imp (fun h => h.2.2))
    (hy.imp (fun h => h.2.2))
    (congrArg (fun t : ↥(S.powerset) => t.val) he)
  exact Subtype.ext (h.eq_of_pairwise
    (fun _ _ _ _ a b => Prod.ext (le_antisymm a.1 b.1) (le_antisymm a.2.1 b.2.1)) hx hy)

instance (n : ℕ) : Finite {l // Chain n l} :=
  finite_lists (Finset.Icc (0,0) ((n:ℤ),(n:ℤ))) _ (fun _ h => h.1) (fun _ h => h.2)

instance (n : ℕ) : Nonempty {l // Chain n l} := ⟨⟨[],by simp [Chain]⟩⟩

theorem Chain.le_upRight (h : Chain n l) (f : Point → ℝ) :
    (l.map f).sum ≤ upRight n f :=
  le_ciSup (f := fun l : {l // Chain n l} => (l.val.map f).sum)
    (Finite.bddAbove_range _) ⟨l,h⟩

theorem upRight_max (n : ℕ) (f : Point → ℝ) :
    ∃ l, Chain n l ∧ upRight n f = (l.map f).sum := by
  obtain ⟨l,hl⟩ := Finite.exists_max (fun l : {l // Chain n l} => (l.val.map f).sum)
  exact ⟨l,l.prop,le_antisymm (ciSup_le hl) (l.prop.le_upRight _)⟩

theorem upRight_le {f : Point → ℝ} {b : ℝ}
    (h : ∀ l, Chain n l → (l.map f).sum ≤ b) : upRight n f ≤ b :=
  ciSup_le fun l => h _ l.prop

theorem upRight_nonneg (n : ℕ) (f : Point → ℝ) : 0 ≤ upRight n f :=
  (show Chain n [] by simp [Chain]).le_upRight f

theorem measurable_upRight {Ω : Type*} [MeasurableSpace Ω]
    {Z : Point → Ω → ℝ} (hZ : ∀ y, Measurable (Z y)) (n : ℕ) :
    Measurable (fun ω => upRight n (fun y => Z y ω)) := by
  apply Measurable.iSup
  intro l
  simp only [← List.sum_toFinset _ l.prop.nodup]
  exact Finset.measurable_fun_sum _ (fun y _ => hZ y)

theorem integrable_upRight {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : Point → Ω → ℝ} (hZ : ∀ y, Measurable (Z y)) (hi : ∀ y, Integrable (Z y) μ) (n : ℕ) :
    Integrable (fun ω => upRight n (fun y => Z y ω)) μ := by
  let S := Finset.Icc (0,0) ((n:ℤ),(n:ℤ))
  have h := integrable_finsetSum S (f := fun y ω => |Z y ω|) (fun y _ => (hi y).abs)
  apply h.mono_nonneg (measurable_upRight hZ n).aestronglyMeasurable
    (ae_of_all _ fun _ => upRight_nonneg _ _)
  refine ae_of_all _ fun ω => upRight_le fun l hl => ?_
  rw [← List.sum_toFinset _ hl.nodup]
  exact (Finset.sum_le_sum (fun i _ => le_abs_self (Z i ω))).trans
    (Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi => hl.1 i (List.mem_toFinset.mp hi)) (fun _ _ _ => abs_nonneg _))

end
end KPZ.Comparison
