module

public import KPZ.Reference.Wedge

@[expose] public section

namespace KPZ.Reference

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability

open Response (walk)

def initialMix (w : Row × State) : State := (splice w.1 w.2.1,w.2.2)

theorem mix_law (a : Rate) :
    MeasurePreserving initialMix ((iid (stepLaw a)).prod (process a)) (process a) :=
  ((splice_law (stepLaw a)).prod (MeasurePreserving.id field)).comp
    ((measurePreserving_prodAssoc _ _ _).symm MeasurableEquiv.prodAssoc)

/-- The exponential change of rates along the initial antidiagonal.
Compare Emrah, Janjigian and Seppäläinen, arXiv:2004.04285, Proposition 2.1. -/
theorem wedge_transform (a b : Rate) (m : ℕ) {j : ℤ} (hj : 0 ≤ j) :
    (∫⁻ w : Row × State, weight (b.val-a.val) (wedge m j w.1 w.2.1 w.2.2)
      ∂(iid (stepLaw a)).prod (process b)) =
      ENNReal.ofReal (factor a b ^ j.toNat * (b.val/a.val)^m) := by
  let s := b.val-a.val
  let g (w : Row × State) := weight s (vertical m j (initialMix w))
  have hg : Measurable g :=
    (measurable_weight s).comp ((measurable_vertical m j).comp (mix_law a).measurable)
  let f (x : Row) := ∫⁻ u, g (x,u) ∂process b
  have hf : Measurable f := hg.lintegral_prod_right
  have hw (x : Row) : walk j x = ∑ i ∈ Finset.Ioc 0 j, x i := by
    simpa using Response.walk_sub hj x
  have hu : Uses (Finset.Ioc 0 j) f := by
    intro x y hxy
    apply lintegral_congr
    intro u
    have he : walk j x = walk j y := by
      rw [hw,hw]
      exact Finset.sum_congr rfl (fun _ hi => hxy hi)
    change weight s (wedge m j x u.1 u.2 - walk j (splice x u.1)) =
      weight s (wedge m j y u.1 u.2 - walk j (splice y u.1))
    rw [wedge_local m j x y _ _ hxy,walk_splice_right _ _ hj,walk_splice_right _ _ hj,he]
  have h₁ (x : Row) (u : State) :
      weight (b.val-a.val) (wedge m j x u.1 u.2) =
      weight s (∑ i ∈ Finset.Ioc 0 j, x i) * g (x,u) := by
    change weight s (wedge m j x u.1 u.2) =
      _ * weight s (wedge m j x u.1 u.2 - walk j (splice x u.1))
    rw [← weight_add,walk_splice_right _ _ hj,hw,add_sub_cancel]
  have h₂ : (∫⁻ x, f x ∂iid (stepLaw b)) = ENNReal.ofReal ((b.val/a.val)^m) := by
    rw [show (∫⁻ x, f x ∂iid (stepLaw b)) =
        ∫⁻ w, g w ∂(iid (stepLaw b)).prod (process b) from
      (lintegral_prod g hg.aemeasurable).symm]
    exact ((mix_law b).lintegral_comp (f := fun w => weight s (vertical m j w))
      (by fun_prop)).trans (vertical_transform b a m j)
  have hh : Measurable (fun w : Row × State =>
      weight (b.val-a.val) (wedge m j w.1 w.2.1 w.2.2)) :=
    (measurable_weight _).comp (measurable_wedge m j)
  rw [lintegral_prod _ hh.aemeasurable]
  simp_rw [h₁,lintegral_const_mul' _ _ (show weight s _ ≠ ∞ from ENNReal.ofReal_ne_top)]
  change (∫⁻ x, weight (b.val-a.val) (∑ i ∈ Finset.Ioc 0 j, x i) * f x ∂iid (stepLaw a)) = _
  rw [tilt_rows a b hf hu,h₂,Int.card_Ioc,sub_zero,
    ENNReal.ofReal_mul (pow_nonneg (factor_pos a b).le _)]


def rainsFactor (a b : Rate) (m : ℕ) (j : ℤ) :=
  factor a b ^ j.toNat * (b.val/a.val)^m

theorem rainsFactor_pos (a b : Rate) (m : ℕ) (j : ℤ) : 0 < rainsFactor a b m j :=
  mul_pos (pow_pos (factor_pos a b) _) (pow_pos (div_pos b.property.1 a.property.1) _)

theorem process_transform {a b c : Rate} {s : ℝ} (hs : 0 ≤ s)
    (hab : b.val-a.val = s) (hbc : c.val-b.val = s) (m : ℕ) {j : ℤ} (hj : 0 ≤ j) :
    (∫⁻ w, weight s (height m w j + 2*m) ∂process b) ≤
      ENNReal.ofReal (rainsFactor a b m j + rainsFactor b c m j) := by
  let μ := ((iid (stepLaw a)).prod (iid (stepLaw b))).prod (process c)
  let X := (Row × Row) × State
  let mid (p : X) : State := (p.1.2,p.2.2)
  let left (p : X) : Row × State := (p.1.1,mid p)
  let right (p : X) : Row × State := (p.1.2,p.2)
  have hl : MeasurePreserving left μ ((iid (stepLaw a)).prod (process b)) :=
    (measurePreserving_prodAssoc _ _ _).comp
      ((MeasurePreserving.id _).prod measurePreserving_snd)
  have hr : MeasurePreserving right μ ((iid (stepLaw b)).prod (process c)) :=
    measurePreserving_snd.prod (MeasurePreserving.id _)
  have hm : MeasurePreserving mid μ (process b) := measurePreserving_snd.comp hl
  let f (p : Row × State) := weight s (wedge m j p.1 p.2.1 p.2.2)
  have hf : Measurable f := (measurable_weight _).comp (measurable_wedge m j)
  have hf₁ : (∫⁻ p, f (left p) ∂μ) = ENNReal.ofReal (rainsFactor a b m j) := by
    rw [hl.lintegral_comp hf]
    unfold f
    rw [← hab]
    exact wedge_transform a b m hj
  have hf₂ : (∫⁻ p, f (right p) ∂μ) = ENNReal.ofReal (rainsFactor b c m j) := by
    rw [hr.lintegral_comp hf]
    unfold f
    rw [← hbc]
    exact wedge_transform b c m hj
  have hh : Measurable (fun w => weight s (height m w j + 2*m)) := by
    unfold height
    fun_prop
  rw [← hm.lintegral_comp hh,
    ENNReal.ofReal_add (rainsFactor_pos _ _ _ _).le (rainsFactor_pos _ _ _ _).le,← hf₁,← hf₂,
    ← lintegral_add_left (f := fun p => f (left p)) (hf.comp hl.measurable)]
  apply lintegral_mono
  intro p
  have he := wedge_bound m j p.1.2 p.2.1 p.1.1 p.2.2
  rcases le_total (wedge m j p.1.2 p.2.1 p.2.2) (wedge m j p.1.1 p.1.2 p.2.2) with h|h
  · rw [max_eq_right h] at he
    exact le_add_right (weight_le hs he)
  rw [max_eq_left h] at he
  exact le_add_left (weight_le hs he)

end
end KPZ.Reference
