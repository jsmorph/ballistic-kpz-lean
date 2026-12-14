module

public import KPZ.Witness.Ticks

@[expose] public section

namespace KPZ.PressureBlocks

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Witness
open scoped Witness

variable {X : Type*}

def peak (R : X → X → X → Prop) (f g : X → ℝ≥0∞) (r : X) :=
  ⨆ p, ⨆ q, ⨆ _ : R r p q, f p*g q

theorem peak_le {R : X → X → X → Prop} {f g : X → ℝ≥0∞} {r : X} {b : ℝ≥0∞}
    (h : ∀ p q, R r p q → f p*g q ≤ b) : peak R f g r ≤ b :=
  iSup_le fun p => iSup_le fun q => iSup_le (h p q)

theorem le_peak {R : X → X → X → Prop} (f g : X → ℝ≥0∞) {r p q : X}
    (h : R r p q) : f p*g q ≤ peak R f g r :=
  le_iSup_of_le p (le_iSup_of_le q (le_iSup_of_le h le_rfl))

def split (r p q : List X) := r = p++q

def Increasing (f : List X → ℝ≥0∞) := ∀ ⦃p q⦄, List.Sublist p q → f p ≤ f q

theorem product_diff {a b u v : ℝ≥0∞}
    (ha : a ≤ b) (hu : u ≤ v) : b*u ≤ a*v+(b-a)*u := by
  calc
    _ = (a+(b-a))*u := by rw [add_tsub_cancel_of_le ha]
    _ ≤ _ := by rw [add_mul]; exact add_le_add_left (mul_le_mul_right hu _) _

variable {f g : List X → ℝ≥0∞}

theorem split_cons (hf : Increasing f) (hg : Increasing g) (x : X) (t : List X) :
    peak split f g (x::t) ≤ f [] * g (x::t) +
      peak split (fun w => f (x::w)-f []) g t := by
  apply peak_le
  intro p q hp
  unfold split at hp
  cases p with
  | nil =>
    simp only [List.nil_append] at hp
    rw [← hp]
    exact le_add_of_nonneg_right bot_le
  | cons y p =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj hp
    apply (product_diff (hf (List.nil_sublist _)) (hg
      ((List.sublist_append_right p q).cons x))).trans
    exact add_le_add le_rfl (le_peak (fun w => f (x::w)-f []) g (show split (p++q) p q from rfl))

variable [MeasurableSpace X] [Countable X] [DiscreteMeasurableSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]

theorem cons_integral (f : List X → ℝ≥0∞) (n : ℕ) :
    (∫⁻ r, f r ∂ticks μ (n+1)) = ∫⁻ x, ∫⁻ t, f (x::t) ∂ticks μ n ∂μ := by
  rw [← (cons_ticks μ n).lintegral_comp (f := f) .of_discrete,
    lintegral_prod _ Measurable.of_discrete.aemeasurable]

theorem split_product (n : ℕ) (hf : Increasing f) (hg : Increasing g) :
    (∫⁻ r, peak split f g r ∂ticks μ n) ≤
      (∫⁻ r, f r ∂ticks μ n) * (∫⁻ r, g r ∂ticks μ n) := by
  induction n generalizing f with
  | zero =>
    rw [ticks_zero,lintegral_dirac,lintegral_dirac,lintegral_dirac]
    apply peak_le
    intro p q hp
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp (Eq.symm hp)
    exact le_rfl
  | succ n ih =>
    let f' (x : X) (w : List X) := f (x::w)-f []
    have hf' (x : X) : Increasing (f' x) := fun _ _ h =>
      tsub_le_tsub_right (hf (h.cons_cons x)) _
    have hg' : (∫⁻ t, g t ∂ticks μ n) ≤ ∫⁻ t, g t ∂ticks μ (n+1) := by
      rw [cons_integral]
      apply le_trans (b := ∫⁻ _ : X, (∫⁻ t, g t ∂ticks μ n) ∂μ) (by simp)
      exact lintegral_mono fun x => lintegral_mono fun t => hg ((List.Sublist.refl _).cons _)
    have he : (∫⁻ r, f r ∂ticks μ (n+1)) =
        f [] + ∫⁻ x, ∫⁻ t, f' x t ∂ticks μ n ∂μ := by
      rw [cons_integral]
      have h (x : X) (t : List X) : f (x::t) = f []+f' x t :=
        (add_tsub_cancel_of_le (hf (List.nil_sublist _))).symm
      simp_rw [h,lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
    rw [he,add_mul,cons_integral]
    apply le_trans (b := ∫⁻ x, ∫⁻ t, f [] * g (x::t) + peak split (f' x) g t
      ∂ticks μ n ∂μ)
    · exact lintegral_mono fun x => lintegral_mono (split_cons hf hg x)
    simp_rw [lintegral_add_left Measurable.of_discrete,
      lintegral_const_mul _ Measurable.of_discrete]
    rw [← cons_integral]
    apply add_le_add le_rfl
    rw [← lintegral_mul_const _ Measurable.of_discrete]
    exact lintegral_mono fun x => (ih (hf' x)).trans (mul_le_mul_right hg' _)

end
end KPZ.PressureBlocks
