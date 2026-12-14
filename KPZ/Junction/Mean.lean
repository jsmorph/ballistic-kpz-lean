module

public import KPZ.Junction.Price

@[expose] public section

namespace KPZ.Junction

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local

namespace Setup

variable (c : Setup)

theorem nodeValue_regular (P : ℕ) (z : Point) : Regular c.Λ (c.nodeValue P z) := by
  obtain ⟨D,hD⟩ := c.nodeValue_bounded
  have hm := c.nodeValue_measurable P z
  exact ⟨hm,(integrable_const D).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hD _ _ _)⟩

theorem residual_regular (P : ℕ) (z : Point) : Regular c.Λ (c.residual P z) := by
  have hh : Regular c.Λ (fun ω => correction c.Λ (c.node P z ω) ω.1) := by
    obtain ⟨hm,hi⟩ := finite_choice (μ := inputs c.Λ) (c.node_measurable P z) (c.node_finite P z)
      (g := fun u ω => correction c.Λ u ω.1)
      (fun _ => (measurable_correction _ _).comp measurable_fst)
      (fun _ => (Road.bits_law _).integrable_comp_of_integrable (integrable_correction _ _))
    exact ⟨hm,hi⟩
  exact (hh.div c.β).sub (c.nodeValue_regular P z)

theorem residual_translate (P : ℕ) (z b : Point) :
    ∀ᵐ ω ∂inputs c.Λ, c.residual P (z+b) ω =
      c.residual P z (shift (c.base b) ω) + potential c.Λ (c.base b) ω.1 / c.β := by
  have hp : ∀ᵐ η ∂world c.Λ, ∀ u, correction c.Λ u (translate (c.base b) η) =
      correction c.Λ (u.shift (c.base b)) η - potential c.Λ (c.base b) η :=
    ae_all_iff.mpr fun _ => correction_translate _ _ _
  filter_upwards [(Road.bits_law c.Λ).quasiMeasurePreserving.ae hp] with ω hw
  rw [residual,residual,c.junction_translate,balance,balance,Marked.shift]
  simp only
  rw [show (shift (c.base b) ω).1 = translate (c.base b) ω.1 by rfl,hw,sub_div]
  ring

theorem integral_residual (P : ℕ) (z y : Point) :
    (∫ ω, c.residual P y ω ∂inputs c.Λ) = ∫ ω, c.residual P z ω ∂inputs c.Λ := by
  let b := y-z
  have hs := shift_law c.Λ (c.base b)
  have hx := c.residual_regular P z
  have hx' : Integrable (fun ω => c.residual P z (shift (c.base b) ω)) (inputs c.Λ) :=
    hs.integrable_comp_of_integrable hx.int
  have hy : Integrable (fun ω : Inputs => potential c.Λ (c.base b) ω.1) (inputs c.Λ) :=
    (Road.bits_law c.Λ).integrable_comp_of_integrable (integrable_potential _ _)
  have he := c.residual_translate P z b
  rw [show z+b = y by unfold b; abel] at he
  rw [integral_congr_ae he,integral_add hx' (hy.div_const _),
    integral_preserving hs hx.meas,integral_div,
    integral_preserving (Road.bits_law _) (measurable_potential _ _),integral_potential c.valid,
    zero_div,add_zero]

theorem junction_mean (P : ℕ) (z y : Point) :
    (∫ ω, c.residual P y ω - c.residual P z ω ∂inputs c.Λ) = 0 := by
  rw [integral_sub (c.residual_regular _ _).int (c.residual_regular _ _).int,
    c.integral_residual P z y,sub_self]

theorem connector_nonnegative (P : ℕ) (z y : Point) {F : Inputs → ℝ}
    (hi : Integrable F (inputs c.Λ))
    (h : ∀ᵐ ω ∂inputs c.Λ, ∃ q p,
      c.Follows ω (c.junction P z ω) (c.junction P y ω) q p ∧ q ≤ F ω) :
    0 ≤ ∫ ω, F ω ∂inputs c.Λ := by
  rw [← c.junction_mean P z y]
  apply integral_mono_ae ((c.residual_regular P y).int.sub (c.residual_regular P z).int) hi
  filter_upwards [c.balance_le,h] with ω hw hx
  obtain ⟨q,p,hq,hx⟩ := hx
  exact (hw _ _ q p hq).trans hx

end Setup

end
end KPZ.Junction
