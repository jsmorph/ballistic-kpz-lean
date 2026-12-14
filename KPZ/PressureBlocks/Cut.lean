module

public import KPZ.PressureBlocks.Rings

@[expose] public section

namespace KPZ.PressureBlocks

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Witness
open scoped Witness

abbrev Rows := List History

abbrev Subrows : Rows → Rows → Prop := List.Forall₂ List.Sublist

def Rising (f : Rows → ℝ≥0∞) := ∀ ⦃p q⦄, Subrows p q → f p ≤ f q

def blanks (n : ℕ) : Rows := List.replicate n []

inductive Cut : Rows → Rows → Rows → Prop where
  | nil : Cut [] [] []
  | here (a b : History) (t : Rows) : Cut ((a++b)::t) (a::blanks t.length) (b::t)
  | later {t u v : Rows} (x : History) (h : Cut t u v) : Cut (x::t) (x::u) ([]::v)

variable {r t u v : Rows} {f g : Rows → ℝ≥0∞} {n : ℕ}

@[simp] theorem blanks_length (n : ℕ) : (blanks n).length = n := List.length_replicate

theorem row_refl (r : Rows) : Subrows r r := by
  induction r with
  | nil => exact .nil
  | cons x t ih => exact .cons (List.Sublist.refl _) ih

theorem blank_rows (ht : t.length = n) : Subrows (blanks n) t := by
  subst n
  induction t with
  | nil => exact .nil
  | cons x t ih => rw [List.length_cons,blanks,List.replicate_succ];exact .cons (List.nil_sublist _) ih

theorem Cut.left (h : Cut t u v) : Subrows u t := by
  induction h with
  | nil => exact .nil
  | here a b t => exact .cons (List.sublist_append_left _ _) (blank_rows rfl)
  | later x _ ih => exact .cons (List.Sublist.refl _) ih

theorem Cut.right (h : Cut t u v) : Subrows v t := by
  induction h with
  | nil => exact .nil
  | here a b t => exact .cons (List.sublist_append_right _ _) (row_refl _)
  | later x _ ih => exact .cons (List.nil_sublist _) ih

theorem cut_cons (hf : Rising f) (hg : Rising g) (x : History) (ht : t.length = n) :
    peak Cut f g (x::t) ≤
      peak split (fun a => f (a::blanks n)) (fun b => g (b::t)) x +
      peak Cut (fun w => f (x::w)-f (x::blanks n)) (fun w => g ([]::w)) t := by
  apply peak_le
  intro p q hp
  cases hp with
  | here a b =>
    rw [ht]
    exact (le_peak (fun a => f (a::blanks n)) (fun b => g (b::t))
      (show split (a++b) a b from rfl)).trans (le_add_of_nonneg_right bot_le)
  | @later _ u v _ h =>
    have hu := h.left.length_eq.trans ht
    apply (product_diff (hf (.cons (List.Sublist.refl _) (blank_rows hu)))
      (hg (.cons (List.Sublist.refl _) h.right))).trans
    exact add_le_add (le_peak (fun a => f (a::blanks n)) (fun b => g (b::t))
      (show split x x [] from (List.append_nil x).symm))
      (le_peak (fun w => f (x::w)-f (x::blanks n)) (fun w => g ([]::w)) h)

def law (B : Box) (n : ℕ) := ticks (historyLaw B 1) n

instance (B : Box) (n : ℕ) : IsProbabilityMeasure (law B n) := by
  unfold law
  infer_instance

theorem head_product (B : Box) (n : ℕ) (hf : Rising f) (hg : Rising g) :
    (∫⁻ x, ∫⁻ t, peak split (fun a => f (a::blanks n)) (fun b => g (b::t)) x
      ∂law B n ∂historyLaw B 1) ≤
    (∫⁻ a, f (a::blanks n) ∂historyLaw B 1) * (∫⁻ r, g r ∂law B (n+1)) := by
  rw [lintegral_lintegral_swap Measurable.of_discrete.aemeasurable]
  have h₁ : Increasing (fun a => f (a::blanks n)) := fun _ _ h => hf (.cons h (row_refl _))
  have h₂ (t : Rows) : Increasing (fun b => g (b::t)) := fun _ _ h => hg (.cons h (row_refl _))
  refine (lintegral_mono (fun t => ring_product B h₁ (h₂ t))).trans_eq ?_
  rw [lintegral_const_mul _ Measurable.of_discrete,
    lintegral_lintegral_swap Measurable.of_discrete.aemeasurable]
  exact congrArg (_ * ·) (cons_integral _ _ n).symm

theorem cut_product (B : Box) (n : ℕ) (hf : Rising f) (hg : Rising g) :
    (∫⁻ r, peak Cut f g r ∂law B n) ≤
      (∫⁻ r, f r ∂law B n) * (∫⁻ r, g r ∂law B n) := by
  induction n generalizing f g with
  | zero =>
    rw [law,ticks_zero,lintegral_dirac,lintegral_dirac,lintegral_dirac]
    apply peak_le
    intro p q hp
    cases hp
    exact le_rfl
  | succ n ih =>
    let f' (x : History) (t : Rows) := f (x::t)-f (x::blanks n)
    let g' (t : Rows) := g ([]::t)
    have hf' (x : History) : Rising (f' x) := fun _ _ h =>
      tsub_le_tsub_right (hf (.cons (List.Sublist.refl _) h)) _
    have hg' : Rising g' := fun _ _ h => hg (.cons (List.Sublist.refl _) h)
    have hu : (∫⁻ t, g' t ∂law B n) ≤ ∫⁻ t, g t ∂law B (n+1) := by
      rw [law,law,cons_integral]
      apply le_trans (b := ∫⁻ _ : History, (∫⁻ t, g' t ∂law B n) ∂historyLaw B 1) (by simp [law])
      exact lintegral_mono fun x => lintegral_mono fun t => hg (.cons (List.nil_sublist _) (row_refl _))
    have he : (∫⁻ r, f r ∂law B (n+1)) =
        (∫⁻ x, f (x::blanks n) ∂historyLaw B 1) +
        ∫⁻ x, ∫⁻ t, f' x t ∂law B n ∂historyLaw B 1 := by
      rw [law,cons_integral,← lintegral_add_left Measurable.of_discrete]
      apply lintegral_congr_ae
      filter_upwards with x
      rw [← (show (∫⁻ _ : Rows, f (x::blanks n) ∂law B n) = f (x::blanks n) by simp),
        ← lintegral_add_left measurable_const]
      apply lintegral_congr_ae
      filter_upwards [ticks_length (historyLaw B 1) n] with t ht
      exact (add_tsub_cancel_of_le (hf (.cons (List.Sublist.refl _) (blank_rows ht)))).symm
    rw [he,add_mul,law,cons_integral]
    apply le_trans (b := ∫⁻ x, ∫⁻ t,
      peak split (fun a => f (a::blanks n)) (fun b => g (b::t)) x + peak Cut (f' x) g' t
      ∂law B n ∂historyLaw B 1)
    · apply lintegral_mono
      intro x
      apply lintegral_mono_ae
      filter_upwards [ticks_length (historyLaw B 1) n] with t ht
      exact cut_cons hf hg x ht
    simp_rw [lintegral_add_left Measurable.of_discrete]
    apply add_le_add (head_product B n hf hg)
    rw [← lintegral_mul_const _ Measurable.of_discrete]
    exact lintegral_mono fun x => (ih (hf' x) hg').trans (mul_le_mul_right hu _)

end
end KPZ.PressureBlocks
