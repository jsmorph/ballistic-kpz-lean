module

public import KPZ.Response.AnnulusCutControl

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Annulus

open Calibration Fields Comparison.Endpoint Comparison.Shape Comparison.Motion

open scoped ENNReal
open Truncation Marks

namespace Grid

variable {n N : ℝ≥0} {e : Experiment} {x : ℤ} {y : Input} {a D L gap : ℝ}
    {g : Ratio} {b m : ℕ} {η : ℝ} {d : Constants g b η} {r : ℕ → ℝ≥0} {A : ℝ}

variable (I : Grid d r m N)

theorem leftover_at (hb : 1 < b) (hm : 0 < m) (hg : Scales g r m A L)
    (c : CutControl n L) (hN : (N:ℝ) ≤ (n:ℝ)^2)
    (he : e.Admissible ⌊(n:ℝ)^2⌋₊ gap) (hgap : 0 < gap)
    (ha : a ∈ Set.Ioc (0:ℝ) N)
    (hG : Except law (failure n) (Global (I.enlarged a) N ⌊(n:ℝ)^2⌋₊ A))
    (ht : 2*exp (-η*m) ≤ failure n) (x : ℤ) :
    (∫⁻ y, I.leftover e n L x y a ^ 2 ∂law) ≤
      ENNReal.ofReal (c.B*(2*small n*wide n x)) ^ 2 := by
  have h₁ : (a.toNNReal:ℝ) ≤ (n:ℝ)^2 := by
    rw [Real.coe_toNNReal _ ha.1.le]
    exact ha.2.trans hN
  have h₂ : (((N:ℝ)-a).toNNReal:ℝ) ≤ (n:ℝ)^2 := by
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr ha.2)]
    exact (sub_le_self _ ha.1.le).trans hN
  have hl := split_law N ha
  have hW : NormBound (cutsLaw N a) (weightBound x) 4 c.B := c.norm _ _ h₂ x
  refine square_rare (I.leftover_measurable e n L x).of_uncurry_right ?_ (hW.comp hl)
    (fun y => by simp only [Function.comp_apply,weightBound]; positivity)
    (mul_nonneg (by unfold small; positivity) (wide_pos _ _).le) ?_
  · filter_upwards [hl.quasiMeasurePreserving.ae (marked_at N a)] with y hp
    refine tsub_le_self.trans (tsub_le_self.trans ?_)
    exact ENNReal.ofReal_le_ofReal (add_le_add (e.X_bound hp x) (e.Y_bound x _))
  have hx : (cutsLaw N a).real (exception n x c.D) ≤
      ((small n)^2 * envelope n x)^2 := c.bad _ _ h₁ h₂ x
  exact (I.leftover_mass hb hm hg c.large he hgap c.nonneg c.clip ha
    (sq_nonneg _) hx hG ht).trans (wide_bound n x (small n))

theorem leftover_square (hb : 1 < b) (hm : 0 < m) (hg : Scales g r m A L)
    (c : CutControl n L) (hN : (N:ℝ) ≤ (n:ℝ)^2)
    (he : e.Admissible ⌊(n:ℝ)^2⌋₊ gap) (hgap : 0 < gap)
    (hG : ∀ a, Except law (failure n) (Global (I.enlarged a) N ⌊(n:ℝ)^2⌋₊ A))
    (ht : 2*exp (-η*m) ≤ failure n) :
    (∫⁻ y, accumulated N (I.leftover e n L) y ^ 2 ∂law) ≤ 1 := by
  refine le_trans (accumulated_square (I.leftover_measurable e n L) (fun a ha x =>
    I.leftover_at hb hm hg c hN he hgap ha (hG a) ht x)) ?_
  apply pow_le_one₀ zero_le
  have hK : 0 ≤ c.B * (2*small n) := mul_nonneg c.scale.le (by unfold small; positivity)
  simp_rw [← mul_assoc c.B (2*small n)]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun x => mul_nonneg hK (wide_pos _ _).le)
    ((summable_wide n).mul_left _), tsum_mul_left]
  have hs : 0 ≤ ∑' x, wide n x := tsum_nonneg fun _ => (wide_pos _ _).le
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (mul_nonneg hK hs)]
  exact ENNReal.ofReal_le_one.mpr
    ((mul_le_mul_of_nonneg_left hN (mul_nonneg hK hs)).trans c.total)

theorem controlled (hb : 1 < b) (hm : 0 < m) (hg : Scales g r m A L)
    (c : CutControl n L) (hN : (N:ℝ) ≤ (n:ℝ)^2)
    (he : e.Admissible ⌊(n:ℝ)^2⌋₊ gap) (hgap : 0 < gap)
    (hG : ∀ a, Except law (failure n) (Global (I.enlarged a) N ⌊(n:ℝ)^2⌋₊ A))
    (ht : 2*exp (-η*m) ≤ failure n) {F : ℝ} (hf : (r (3*m+1):ℝ) ≤ F) :
    (∫⁻ y, totalWeight e N y ^ 2 ∂law) ≤ ENNReal.ofReal (budget d m L F) ^ 2 :=
  I.integral_bound hg (he.separated hgap) (by linarith only [c.nonneg,c.clip])
    (I.leftover_square hb hm hg c hN he hgap hG ht) hf

end Grid

end Annulus

end Coordinates

end Response

end
end KPZ
