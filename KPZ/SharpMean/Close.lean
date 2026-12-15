module

public import KPZ.SharpMean.Logarithm

@[expose] public section

namespace KPZ.SharpMean

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Intervals Calibration Fields Comparison.Endpoint Comparison.Shape Comparison.Motion

variable {a b c d e u v r z ξ ξ' q p ε η δ A K M D H C R : ℝ} {t h n : ℝ≥0}
  {x y i j k o : ℤ} {ω : Slice} {ρ : Timeline} {S : Set ℝ}

open Centered

def Concentrates (ξ : ℝ) :=
  ∃ A p : ℝ, 1 ≤ A ∧ 1 ≤ p ∧ ∀ᶠ t : ℝ≥0 in atTop, Concentration t A p (strongCost t ξ)

def Close (t : ℝ≥0) (D H ξ : ℝ) (ω : Slice) :=
  ∀ i o : ℤ, i = 0 ∨ o = 0 → Within t (o-i) D →
    |Q0 t i o ω - B t (o-i)| ≤ H*D^ξ*beta t

private theorem positions (ht : 0 < t) (hD : 1 ≤ D) (h : i = 0 ∨ o = 0)
    (hw : Within t (o-i) D) :
    |(i:ℝ)| ≤ D*spatialWidth t ∧ |(o:ℝ)| ≤ D*spatialWidth t := by
  have hh : |((0:ℤ):ℝ)| ≤ D*spatialWidth t := by
    rw [Int.cast_zero,abs_zero]
    exact mul_nonneg (zero_le_one.trans hD) (spatialWidth_pos ht).le
  rcases h with rfl|rfl
  · exact ⟨hh,by simpa using hw.site⟩
  exact ⟨by simpa using hw.site,hh⟩

theorem close (hξ : 0 < ξ) (hx : ξ < ξ') (hx' : ξ' < 1/2) (h : Concentrates ξ)
    (hK : 0 < K) :
    ∃ H : ℝ, 0 < H ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ D : ℝ, 1 ≤ D → D ≤ K*t →
      Except (clocks t) (1/20) (Close t D H ξ') := by
  obtain ⟨A,p,hA,_,h⟩ := h
  obtain ⟨C,q,r,δ,hC,hq,hr,hδ,hu⟩ := strong_uniform_of_tail (p := p) hξ (hx.trans hx') hA h
  obtain ⟨H,hH,he⟩ := probability hC hq hr hδ hx hK
  refine ⟨H,hH,?_⟩
  filter_upwards [hu,he,eventually_gt_atTop 0] with t hu he ht D hD hDt
  obtain ⟨u,h₁,h₂,h₃,h₄⟩ := he D hD hDt
  have hh : Except (clocks t) (1/20) (StrongPair t D (C*u^q) ξ) :=
    (hu D u hD h₁ h₂).trans h₃
  apply hh.imp
  intro ω hω i o hio hw
  obtain ⟨hi,ho⟩ := positions ht hD hio hw
  have h₅ := (hω i o hi ho (by simpa only [Int.cast_sub] using hw.speed)).2
  have h₆ := rpow_le_rpow (by have := B_nonneg t (o-i); have := beta_pos t; positivity)
    hw.mean hξ.le
  have hb := beta_pos t
  refine h₅.trans ?_
  rw [strongCost,mul_comm (beta t),← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left h₆ (by positivity : 0 ≤ C*u^q)).trans h₄) hb.le

end
end KPZ.SharpMean
