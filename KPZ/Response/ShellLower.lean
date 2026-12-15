module

public import KPZ.Response.ShellTheorem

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

structure InWindow (S : Set ℝ) (k : ℕ) (a b : ℝ) : Prop where
  left : a ∈ S
  right : b ∈ S
  low : -(dyad k:ℝ) ≤ a
  time : a ≤ b
  high : b ≤ dyad k

variable {d : ComparisonData} {S : Set ℝ} {y : Input} {D l k : ℕ}
    {a b c f H B : ℝ} {i : ℤ} {w : List Move}

theorem InWindow.sub (h : InWindow S k a b) (hc : c ∈ S) (hf : f ∈ S)
    (ha : a ≤ c) (ht : c ≤ f) (hb : f ≤ b) : InWindow S k c f :=
  ⟨hc,hf,h.low.trans ha,ht,hb.trans h.high⟩

theorem InWindow.span (h : InWindow S k a b) : b-a ≤ 2*(dyad k:ℝ) :=
  by linarith only [h.high,h.low]

def ComparisonData.uniform (d : ComparisonData) (k l : ℕ) (B : ℝ) :=
  d.constant*(size d.Z k l B)^d.p*(2:ℝ)^d.γ

theorem ComparisonData.uniform_pos (d : ComparisonData) (k l : ℕ) (hB : 0 ≤ B) :
    0 < d.uniform k l B := by
  have hc := d.constant_pos
  have hs := zero_lt_one.trans_le (size_ge d.confidence hB k l)
  unfold uniform
  positivity

theorem ComparisonData.error_full (d : ComparisonData) (k l : ℕ) (B : ℝ) :
    d.error k l B (2*dyad k) = d.uniform k l B * beta (dyad k) := by
  rw [error,uniform,mul_div_cancel_right₀ _ (NNReal.coe_pos.mpr (dyad_pos k)).ne']

theorem Tested.lower (h : Tested d S y D l) (hk : k < D) (ha : InWindow S k a b)
    (hw : Segment (read y a b) i w) (hB : 0 ≤ B) (hr : Boxed (dyad k) B i w)
    (hH : 1 ≤ H) (hb : b-a ≤ H) :
    (1-d.ε)*bill (1/2) H ((endpoint i w:ℝ)-i) + earned a b w ≤ d.error k l B H := by
  rcases ha.time.eq_or_lt with he|ht
  · subst b
    obtain ⟨A,hA⟩ := hw.exists
    rw [h.mesh.empty ha.left] at hA
    cases hA
    simpa only [endpoint,score,earned,sub_self,cone_half.bill_zero,mul_zero,Nat.cast_zero,
      sub_zero,zero_add] using
      (d.error_pos k l hB (zero_lt_one.trans_le hH)).le
  have h₁ := h.estimate hk hB hH ha.left ha.right ha.low ht ha.high hb
  exact (add_le_add (mul_le_mul_of_nonneg_left (cone_half.bill_decreasing (sub_pos.mpr ht) hb _)
    (sub_nonneg.mpr d.small)) le_rfl).trans (h₁.lower hw hr)

theorem Tested.earned_le (h : Tested d S y D l) (hk : k < D) (ha : InWindow S k a b)
    (hw : Segment (read y a b) i w) (hB : 0 ≤ B) (hr : Boxed (dyad k) B i w)
    (hH : 1 ≤ H) (hb : b-a ≤ H) :
    earned a b w ≤ d.error k l B H :=
  (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr d.small)
    (cone_half.bill_nonneg (zero_le_one.trans hH) _))).trans
      (h.lower hk ha hw hB hr hH hb)

theorem Tested.full (h : Tested d S y D l) (hk : k < D) (ha : InWindow S k a b)
    (hw : Segment (read y a b) i w) (hB : 0 ≤ B) (hr : Boxed (dyad k) B i w) :
    (1-d.ε)*bill (1/2) (2*dyad k) ((endpoint i w:ℝ)-i) + earned a b w ≤
      d.uniform k l B * beta (dyad k) := by
  rw [← d.error_full]
  exact h.lower hk ha hw hB hr
    (one_le_mul_of_one_le_of_one_le (by norm_num) (by exact_mod_cast dyad_ge k)) ha.span

end Shell

end Coordinates

end Response

end
end KPZ
