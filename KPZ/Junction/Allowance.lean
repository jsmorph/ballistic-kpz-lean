module

public import KPZ.Junction.Collect
public import KPZ.Lattice.Power

@[expose] public section

namespace KPZ.Junction

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road

def listBound (P : ℕ) : ℝ :=
  48*((2*radius P:ℕ)+1)^2*Real.sqrt (max (lightBound P) 1)

def chainBound (P : ℕ) : ℝ := 2*joinBound P*listBound P

theorem listBound_pos (P : ℕ) : 0 < listBound P := by
  unfold listBound
  positivity

theorem chainBound_pos (P : ℕ) : 0 < chainBound P :=
  mul_pos (mul_pos (by norm_num) (joinBound_pos _)) (listBound_pos _)

namespace Setup

variable (c : Setup) {J P T : ℕ} {z y : Point}

theorem light_list (P : ℕ) (z : Point) (L : ℕ) :
    Integrable (fun ω => Lattice.bestList z L 1 (fun x => c.light P x ω)) (inputs c.Λ) ∧
      (∫ ω, Lattice.bestList z L 1 (fun x => c.light P x ω) ∂inputs c.Λ) ≤ listBound P * (L+1) := by
  obtain ⟨hi,hb⟩ := (c.light_range P).sparse_power (k := 15) (M := lightBound P)
    (c.light_measurable P) (c.light_nonneg P) (by decide)
    (fun x u hu => c.light_tail P x hu) z L 1
  exact ⟨hi,hb.trans (le_of_eq (by rw [Nat.cast_one,mul_one,listBound,mul_right_comm]))⟩

theorem allowance_bound (P : ℕ) (z y : Point) :
    Integrable (c.allowance P z y) (inputs c.Λ) ∧
      (∫ ω, c.allowance P z y ω ∂inputs c.Λ) ≤ chainBound P * ((↑(y.1-z.1).toNat:ℝ)+1) := by
  obtain ⟨hi,hb⟩ := c.light_list P z (y.1-z.1).toNat
  have hx := hi.const_mul (2*joinBound P)
  have hy : Integrable (fun ω => c.residual P y ω-c.residual P z ω) (inputs c.Λ) :=
    (c.residual_regular P y).int.sub (c.residual_regular P z).int
  refine ⟨hx.sub hy,?_⟩
  unfold allowance
  rw [integral_sub hx hy,c.junction_mean,sub_zero,integral_const_mul,chainBound,mul_assoc (2*_)]
  exact mul_le_mul_of_nonneg_left hb (mul_nonneg (by norm_num) (joinBound_pos _).le)

theorem adaptive_saving (hs : Spacing J P) (ht : 0 < T) {F : Inputs → ℝ}
    (hi : Integrable F (inputs c.Λ))
    (h : ∀ᵐ ω ∂inputs c.Λ, ∃ w, Separated J T z y w ∧ F ω ≤ c.collected P T w ω) :
    (∫ ω, F ω ∂inputs c.Λ) ≤ chainBound P * ((↑(y.1-z.1).toNat:ℝ)+1) := by
  obtain ⟨hu,hb⟩ := c.allowance_bound P z y
  apply (integral_mono_ae hi hu ?_).trans hb
  filter_upwards [c.collected_le hs ht,h] with ω hw hx
  obtain ⟨w,hw',he⟩ := hx
  exact he.trans (hw z y w hw')

end Setup

end
end KPZ.Junction
