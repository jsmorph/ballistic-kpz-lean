module

public import KPZ.Panels.Runs

@[expose] public section

namespace KPZ.Panels

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction KPZ.Lattice

variable {c : Setup} {J P R M : ℕ} {s l h k : ℤ} {ω : Inputs} {κ ξ A q : ℝ} {B : ℤ → Prop}

def losses (c : Setup) (P R M : ℕ) (κ A ξ q : ℝ) (s : ℤ) (B : ℤ → Prop)
    (ω : Inputs) (i : ℤ) :=
  4*ξ + 3*high A (bill c P (s,i) ω) + burden κ A R M * bit (crowded q M B (i/R))

theorem burden_nonneg (R M : ℕ) (hκ : 0 ≤ κ) (hA : 0 ≤ A) : 0 ≤ burden κ A R M := by
  unfold burden
  positivity

theorem fee_nonneg (R M : ℕ) (hκ : 0 ≤ κ) (hA : 0 ≤ A) (hξ : 0 ≤ ξ) :
    0 ≤ fee κ A ξ R M := by
  unfold fee burden
  positivity

theorem lost_sum (hκ : 0 ≤ κ) (hξ : 0 ≤ ξ) (hA : 0 ≤ A)
    (hq : 0 ≤ q) (ht : (4*κ+2*A)*q ≤ ξ)
    (hr : 0 < R) (hm : 0 < M) (hc : 2*κ*depth P+A ≤ ξ*R)
    (hl : l ≤ h) (B : ℤ → Prop) :
    ∑ i ∈ Finset.Icc (l/(R:ℤ)) (h/(R:ℤ)), lost P R κ ξ A (B i) ≤
      fee κ A ξ R M + 4*ξ*span l h +
      burden κ A R M * ∑ i ∈ Finset.Icc l h, bit (crowded q M B (i/R)) := by
  let u := l/(R:ℤ)
  let v := h/(R:ℤ)
  have hu : u ≤ v := Int.ediv_le_ediv (by exact_mod_cast hr) hl
  have hs := span_nonneg hu
  have hm' := run_count B hq hm hu
  have hv := floor_sum (fun i => bit (crowded q M B i)) (fun _ => bit_nonneg _) hr hl
  have he := floor_length hr l h
  have ha : 0 ≤ (4*κ+2*A)*R := by positivity
  have ht' := mul_le_mul_of_nonneg_right ht (mul_nonneg (Nat.cast_nonneg (α := ℝ) R) hs)
  have hc' := mul_le_mul_of_nonneg_right hc hs
  have hb := mul_le_mul_of_nonneg_left hm' ha
  have hd := mul_le_mul_of_nonneg_left hv (burden_nonneg R M hκ hA)
  have he' := mul_le_mul_of_nonneg_left he hξ
  have h₀ := mul_nonneg hξ (span_nonneg hl)
  have h₁ := mul_nonneg hξ (Nat.cast_nonneg (α := ℝ) R)
  change ∑ i ∈ Finset.Icc u v, lost P R κ ξ A (B i) ≤ _
  simp only [lost,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,real_count hu,
    ← Finset.mul_sum]
  unfold u v at hb ht' hc' ⊢
  unfold fee burden
  unfold burden at hd
  linarith only [ht',hc',hb,hd,he',h₀,h₁]

theorem project (hs : Spacing J P) (hR : depth P ≤ R) (hκ : 0 ≤ κ)
    (hξ : 0 ≤ ξ) (hA : 0 ≤ A) (hq : 0 ≤ q) (ht : (4*κ+2*A)*q ≤ ξ)
    (hm : 0 < M) (hc : 2*κ*depth P+A ≤ ξ*R)
    (hb : Screen c J P R κ ξ s ω B) (w : Piece c J P s l h ω) (hl : l ≤ h) :
    κ*travel c w.a w.b ≤ w.q + fee κ A ξ R M +
      ∑ i ∈ Finset.Icc l h, losses c P R M κ A ξ q s B ω i := by
  have hr : 0 < R := by unfold depth at hR; omega
  have h₁ := coarse hs hR hκ hξ hA hb w hl
  have h₂ := lost_sum hκ hξ hA hq ht hr hm hc hl B
  simp only [losses,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,real_count hl,
    ← Finset.mul_sum]
  unfold spill at h₁
  linarith only [h₁,h₂]

end
end KPZ.Panels
