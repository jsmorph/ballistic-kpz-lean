module

public import KPZ.Response.HorizonConstants

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

open KPZ.Response.Trials

namespace Shell

open Calibration Fields Comparison.Endpoint Comparison.Shape Annulus Geometry
open Band

open Coarse

structure Stage (g : Descent) (S : Set ℝ) (c : Center) (N : ℝ≥0) (l j : ℕ) (a b : ℝ) : Prop
    extends Around S c N l a b where
  first : ∃ m : ℤ, a = m
  last : ∃ m : ℤ, b = m
  length : b-a = g.stage l j

variable {g : Descent} {d : ComparisonData} {S : Set ℝ} {y : Input} {D l j : ℕ}
    {c : Center} {N : ℝ≥0} {a b : ℝ}

theorem Horizon.central (h : Horizon d S y D l c N) (g : Descent) :
    Stage g S c N l 0 (-8*dyad l) (8*dyad l) := by
  have h₁ : -8*(dyad l:ℝ) = ((-8*2^l:ℤ):ℝ) := by simp [dyad_real]
  have h₂ : 8*(dyad l:ℝ) = ((8*2^l:ℤ):ℝ) := by simp [dyad_real]
  refine ⟨⟨⟨h₁.symm ▸ h.integer _,h₂.symm ▸ h.integer _,
    by linarith only [h.before],by linarith only [(dyad l).coe_nonneg],h.after⟩,
    le_rfl,le_rfl⟩,⟨_,h₁⟩,⟨_,h₂⟩,?_⟩
  rw [g.stage_zero]
  ring

theorem Stage.window (h : Stage g S c N l j a b) : InWindow S (g.index l j) a b := by
  have h₀ : b-a = dyad (g.index l j) := h.length
  exact ⟨h.left,h.right,by linarith only [h₀,h.after,(dyad l).coe_nonneg],h.time,
    by linarith only [h₀,h.before,(dyad l).coe_nonneg]⟩

theorem Stage.extend (h : Stage g S c N l j a b) (hy : Horizon d S y D l c N)
    (ht : 2*(g.stage l (j+1):ℝ) ≤ N) :
    (∃ v, b ≤ v ∧ Stage g S c N l (j+1) a v) ∨
    (∃ u, u ≤ a ∧ Stage g S c N l (j+1) u b) := by
  let H : ℝ := g.stage l (j+1)
  have h₁ : b-a ≤ H := h.length.trans_le
    (NNReal.coe_le_coe.mpr (g.stage_mono l (Nat.le_succ j)))
  have h₂ : H = ((2^g.index l (j+1):ℤ):ℝ) := by simp [H,dyad_real]
  rcases le_total (a+H) ((N:ℝ)-c.2) with hv|hv
  · have h₃ : b ≤ a+H := by linarith only [h₁]
    obtain ⟨m,hm⟩ := h.first
    have h₄ : a+H = ((m+2^g.index l (j+1):ℤ):ℝ) := by rw [hm,h₂,Int.cast_add]
    exact .inl ⟨_,h₃,⟨⟨h.left,h₄.symm ▸ hy.integer _,h.start,h.time.trans h₃,hv⟩,
      h.before,h.after.trans h₃⟩,h.first,⟨_,h₄⟩,add_sub_cancel_left _ _⟩
  have h₃ : b-H ≤ a := by linarith only [h₁]
  have h₄ : -c.2 ≤ b-H := by
    change 2*H ≤ (N:ℝ) at ht
    linarith only [ht,hv,h.time]
  obtain ⟨m,hm⟩ := h.last
  have h₅ : b-H = ((m-2^g.index l (j+1):ℤ):ℝ) := by rw [hm,h₂,Int.cast_sub]
  exact .inr ⟨_,h₃,⟨⟨h₅.symm ▸ hy.integer _,h.right,h₄,h₃.trans h.time,h.stop⟩,
    h₃.trans h.before,h.after⟩,⟨_,h₅⟩,h.last,sub_sub_cancel _ _⟩

def Covers (g : Descent) (D : ℕ) (N : ℝ≥0) :=
  ∀ ⦃k : ℕ⦄, (dyad k:ℝ) ≤ (g.K:ℝ)^3*N → k < D

theorem Covers.index (h : Covers g D N) (ht : 2*(g.stage l j:ℝ) ≤ N) :
    g.index l j < D := by
  have hK : 1 ≤ (g.K:ℝ)^3 := one_le_pow₀ g.one.le
  exact h ((show (g.stage l j:ℝ) ≤ N by linarith only [ht,N.coe_nonneg]).trans
    (le_mul_of_one_le_left N.coe_nonneg hK))

end Shell

end Coordinates

end Response

end
end KPZ
