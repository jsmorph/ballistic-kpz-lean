module

public import KPZ.CurrentDerivatives.Laplace
import Mathlib.Analysis.Calculus.SmoothSeries

@[expose] public section

namespace KPZ.CurrentDerivatives

open Filter Topology Set
open scoped ContDiff
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {S : Set Slopes} {φ : ℕ → Slopes → V} {g : Slopes → V} {u : ℕ → ℕ → ℝ}

structure Series (S : Set Slopes) (φ : ℕ → Slopes → V) (u : ℕ → ℕ → ℝ) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (φ i)
  bound : ∀ k i x, x ∈ S → ‖iteratedFDeriv ℝ k (φ i) x‖ ≤ u k i
  summable : ∀ k, Summable (u k)

namespace Series

theorem shifted (h : Series S φ u) :
    Series S (fun i => fderiv ℝ (φ i)) (fun k => u (k+1)) := by
  refine ⟨fun i => (h.smooth i).fderiv_right (by simp),fun k i x hx => ?_,
    fun k => h.summable _⟩
  rw [norm_iteratedFDeriv_fderiv]
  exact h.bound _ _ _ hx

theorem norms (h : Series S φ u) {x : Slopes} (hx : x ∈ S) :
    Summable (fun i => ‖φ i x‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => by
    simpa only [norm_iteratedFDeriv_zero] using h.bound 0 i x hx) (h.summable 0)

variable [CompleteSpace V]

theorem derivative (h : Series S φ u) (ho : IsOpen S) (hc : IsPreconnected S)
    (he : ∀ x ∈ S, g x = ∑' i, φ i x) {x : Slopes} (hx : x ∈ S) :
    HasFDerivAt g (∑' i, fderiv ℝ (φ i) x) x := by
  refine (hasFDerivAt_tsum_of_isPreconnected (f := φ) (f' := fun i => fderiv ℝ (φ i))
    (h.summable 1) ho hc (fun i z _ => ((h.smooth i).differentiable (by simp)
      z).hasFDerivAt) ?_ hx (h.norms hx).of_norm hx).congr_of_eventuallyEq ?_
  · intro i z hz
    simpa only [norm_iteratedFDeriv_zero] using h.shifted.bound 0 i z hz
  filter_upwards [ho.mem_nhds hx] with y hy
  exact he y hy

theorem estimate (h : Series S φ u) (ho : IsOpen S) (hc : IsPreconnected S)
    (he : ∀ x ∈ S, g x = ∑' i, φ i x) (k : ℕ) :
    ContDiffOn ℝ k g S ∧ ∀ x ∈ S, ‖iteratedFDeriv ℝ k g x‖ ≤ ∑' i, u k i := by
  induction k generalizing V u with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    refine ⟨fun _ hx => (h.derivative ho hc he hx).continuousAt.continuousWithinAt,fun x hx => ?_⟩
    rw [norm_iteratedFDeriv_zero,he x hx]
    have hs := h.norms hx
    exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum
      (fun i => by simpa using h.bound 0 i x hx) (h.summable _))
  | succ k ih =>
    obtain ⟨hl,hu⟩ := ih (g := fderiv ℝ g) h.shifted
      (fun x hx => (h.derivative ho hc he hx).fderiv)
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen ho]
    refine ⟨⟨fun _ hx => (h.derivative ho hc he hx).differentiableAt.differentiableWithinAt,
      by simp,hl⟩,fun x hx => ?_⟩
    rw [← norm_iteratedFDeriv_fderiv]
    exact hu x hx

end Series
end
end KPZ.CurrentDerivatives
