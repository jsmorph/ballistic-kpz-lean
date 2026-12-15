module

public import KPZ.Response.AnnulusControl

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

def distanceAt (t : ℝ≥0) (x j : ℤ) := |(j:ℝ)-x|/spatialWidth t

variable {r t : ℝ≥0} {i j : ℤ}

theorem distanceAt_nonneg (hr : 0 < r) (i j : ℤ) : 0 ≤ distanceAt r i j :=
  div_nonneg (abs_nonneg _) (spatialWidth_pos hr).le

theorem distanceAt_mono (hr : 0 < r) (ht : r ≤ t) (i j : ℤ) :
    distanceAt t i j ≤ distanceAt r i j :=
  div_le_div_of_nonneg_left (abs_nonneg _) (spatialWidth_pos hr) (spatialWidth_mono hr ht)

namespace Ratio

variable (g : Ratio)

def zone (S : Set ℝ) (r : ℝ≥0) (t : ℝ) (x : ℤ) : Zone :=
  ⟨S,t-g.K*(g.K*(r:ℝ)),t-r,x,g.K*(g.K*r)⟩

def factor := 4+(g.K:ℝ)^2

theorem factor_ge : 1 ≤ g.factor := by
  unfold factor
  linarith [sq_nonneg (g.K:ℝ)]

theorem total (r : ℝ≥0) : r ≤ g.K*(g.K*r) := (g.le r).trans (g.le _)

theorem horizon (S : Set ℝ) (r : ℝ≥0) (t : ℝ) (x : ℤ) :
    (g.zone S r t x).v - (g.zone S r t x).u ≤ (g.zone S r t x).n := by
  simp only [zone,NNReal.coe_mul,NNReal.coe_natCast]
  linarith [r.coe_nonneg]

variable {Y B C p a b t : ℝ} {S : Set ℝ} {x : ℤ} {y : Input}

def price (Y B : ℝ) := g.factor * Y + 2*log (2+B)

theorem price_ge (hY : 1 ≤ Y) (hB : 0 ≤ B) : 1 ≤ g.price Y B :=
  (one_le_mul_of_one_le_of_one_le g.factor_ge hY).trans
    (le_add_of_nonneg_right (mul_nonneg (by norm_num) (log_two_add hB)))

theorem weight_le (hr : 1 ≤ r) (hY : 1 ≤ Y) (hs : (r:ℝ) ≤ b-a)
    (hi : distanceAt (g.K*(g.K*r)) x i ≤ B) :
    (g.zone S r t x).weightAt a b i Y ≤ g.price Y B := by
  have hr₀ := zero_lt_one.trans_le hr
  have ht := hr₀.trans_le (g.total r)
  have hr' := NNReal.coe_pos.mpr hr₀
  have hi' := distanceAt_nonneg ht x i
  have h₁ : (r:ℝ) ≤ spanScale a b := by
    rw [spanScale,NNReal.coe_max]
    apply le_max_of_le_right
    rwa [span (by linarith)]
  have h₂ : ((g.K*(g.K*r):ℝ≥0):ℝ)/spanScale a b ≤ (g.K:ℝ)^2 := by
    rw [div_le_iff₀ (hr'.trans_le h₁),NNReal.coe_mul,NNReal.coe_mul,NNReal.coe_natCast,
      ← mul_assoc,← sq]
    exact mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)
  have h₃ := log_le_sub_one_of_pos (by positivity :
    0 < 2+((g.K*(g.K*r):ℝ≥0):ℝ)/spanScale a b)
  have h₄ := log_le_log (by linarith : 0 < 2+distanceAt (g.K*(g.K*r)) x i) (add_le_add_right hi 2)
  have h₅ := log_two_add (hi'.trans hi)
  have h₆ := mul_le_mul_of_nonneg_left hY (by positivity : 0 ≤ 3+(g.K:ℝ)^2)
  unfold Zone.weightAt zone Comparison.Shape.weight price factor
  dsimp only
  unfold distanceAt at h₄
  linarith only [h₂,h₃,h₄,h₅,h₆]

theorem estimate (hr : 1 ≤ r) (hY : 1 ≤ Y) (hC : 0 ≤ C)
    (h : (g.zone S r t x).Control g.ε C p Y y)
    (hs : (g.zone S r t x).Span a b) (ha : (r:ℝ) ≤ b-a)
    (hi : distanceAt (g.K*(g.K*r)) x i ≤ B ∨ distanceAt (g.K*(g.K*r)) x j ≤ B) :
    Estimate (1/2) g.ε (duration a b) (C*g.price Y B)
      (C*(g.price Y B)^p*beta (g.K*(g.K*r))) i j (read y a b) := by
  have hp := NNReal.coe_pos.mpr (zero_lt_one.trans_le hr)
  have ht : spanScale a b ≤ g.K*(g.K*r) := by
    refine max_le (hr.trans (g.total r)) ?_
    rw [← NNReal.coe_le_coe,span hs.time.le,NNReal.coe_mul,NNReal.coe_mul,NNReal.coe_natCast]
    have hu := hs.start
    have hv := hs.stop
    simp only [zone] at hu hv
    linarith only [hu,hv,hp]
  have hw := zero_lt_one.trans_le hr |>.trans_le (g.total r)
  have hB := hi.elim ((distanceAt_nonneg hw x i).trans ·) ((distanceAt_nonneg hw x j).trans ·)
  have he := zero_lt_one.trans_le (g.price_ge hY hB)
  exact (h hs i j _ (hi.imp (g.weight_le hr hY ha) (g.weight_le hr hY ha))).mono le_rfl
    (mul_le_mul_of_nonneg_left (beta_mono (spanScale_pos _ _) ht) (by positivity))

theorem absorb (hC : 0 < C) (hp : 0 < p) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ Y B : ℝ, 1 ≤ Y → 0 ≤ B →
      C*(g.price Y B)^p ≤ B/1024 + H*Y^p := by
  obtain ⟨D,hD,h⟩ := log_power_absorb hC hp (by norm_num : (0:ℝ) < 1/1024)
  have hf := zero_lt_one.trans_le g.factor_ge
  refine ⟨1+D*g.factor^p,le_add_of_nonneg_right (by positivity),?_⟩
  intro Y B hY hB
  have hy := zero_lt_one.trans_le hY
  have hs := h (2+B) (g.factor*Y) (by linarith)
    (one_le_mul_of_one_le_of_one_le g.factor_ge hY)
  rw [mul_rpow hf.le hy.le] at hs
  unfold price
  linarith only [hs,one_le_rpow hY hp.le]

end Ratio

end Annulus

end Coordinates

end Response

end
end KPZ
