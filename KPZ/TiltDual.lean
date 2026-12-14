module

public import KPZ.TiltSeries
public import KPZ.Support.Differentiability

@[expose] public section

namespace KPZ

open Set
open scoped NNReal
noncomputable section

theorem tiltSpeed_support {b m : ℝ} (hb : |b| < 1)
    (hm : m ∈ Icc (slopePlus b) (slopeMinus b)) :
    tiltSpeed (-m) = profile b - m*b := by
  rw [tiltSpeed_eq, support_dual hb hm]

theorem tiltMean_support {b m : ℝ} (hb : |b| < 1)
    (hm : m ∈ Icc (slopePlus b) (slopeMinus b)) (t : ℝ≥0) :
    tiltMean (-m) t ≤ (profile b - m*b) * t := by
  rw [← tiltSpeed_support hb hm]
  exact tiltMean_le _ _

theorem tiltSpeed_zero : tiltSpeed 0 = speed := (tiltSpeed_eq _).trans dual_zero

theorem tiltSpeed_even (p : ℝ) : tiltSpeed (-p) = tiltSpeed p := by
  rw [tiltSpeed_eq, tiltSpeed_eq, dual_even]

theorem tiltSpeed_lipschitz (p q : ℝ) : |tiltSpeed p - tiltSpeed q| ≤ |p-q| := by
  rw [tiltSpeed_eq, tiltSpeed_eq]
  exact dual_lipschitz p q

theorem tiltSpeed_convex : ConvexOn ℝ univ tiltSpeed := by
  rw [funext tiltSpeed_eq]
  exact dual_convex

theorem tiltSpeed_of_no_corner (h : ∀ b : ℝ, |b| < 1 → slopePlus b = slopeMinus b) :
    ContDiffOn ℝ 1 profile (Ioo (-1) 1) ∧
    (∀ p : ℝ, IsGreatest ((fun a => profile a + p*a) '' Icc (-1 : ℝ) 1) (tiltSpeed p)) ∧
    ∀ p : ℝ, p ≠ 0 → tiltSpeed 0 < tiltSpeed p := by
  obtain ⟨hc,hs⟩ := differentiability_of_no_corner h
  refine ⟨hc,tiltSpeed_max,fun p hp => ?_⟩
  rw [tiltSpeed_zero, tiltSpeed_eq]
  exact hs p hp

end
end KPZ
