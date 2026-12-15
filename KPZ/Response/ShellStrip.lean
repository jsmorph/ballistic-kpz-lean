module

public import KPZ.Response.ShellRate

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

structure Strip (g : Descent) (d : ComparisonData) (n : ℕ) (S : Set ℝ) (y : Input)
    (r : ℝ≥0) (B M a b : ℝ) (i : ℤ) (w : List Move) : Prop extends Optimal S y r B a b i w where
  length_ge : g.low n*r ≤ b-a
  length_le : b-a ≤ g.high n*r
  bound : bill (1/2) (b-a) ((endpoint i w:ℝ)-i) ≤ M*g.rate d^n*beta r

variable {g : Descent} {d : ComparisonData} {n : ℕ} {r : ℝ≥0}
    {a b c B M : ℝ} {S : Set ℝ} {y : Input} {i : ℤ} {w p q : List Move}

theorem Strip.long (h : Strip g d n S y r B M a b i w)
    (hr : g.Ready d n B r) : (g.K:ℝ) ≤ b-a := hr.time.trans h.length_ge

theorem Strip.tilt (h : Strip g d n S y r B M a b i w)
    (hr : g.Ready d n B r) : g.A*|((endpoint i w:ℝ)-i)/(b-a)| ≤ 1/2 := by
  have ht := g.pos.trans_le (h.long hr)
  have h₁ := sites_difference h.boxed.start h.boxed.finish
  rw [abs_div,abs_of_pos ht,← mul_div_assoc,div_le_iff₀ ht]
  linarith only [mul_le_mul_of_nonneg_left h₁ g.factor.le,hr.tilt,h.length_ge]

theorem Strip.compare (h : Strip g d n S y r B M a b i (p++q))
    (hy : Test d S y r) (he : d.ε = g.ε) (hr : g.Ready d n B r) (hB : 0 ≤ B)
    (hp : Optimal S y r B a c i p) (hq : Optimal S y r B c b (endpoint i p) q)
    (h₁ : 1 ≤ c-a) (h₂ : 1 ≤ b-c) :
    (1-g.ε)*(bill (1/2) (c-a) ((endpoint i p:ℝ)-i) +
      bill (1/2) (b-c) ((endpoint i (p++q):ℝ)-endpoint i p)) ≤
    (1+g.ε)*bill (1/2) (b-a) ((endpoint i (p++q):ℝ)-i) +
      3*(d.budget B*g.high n^d.γ)*beta r := by
  have h₃ := h.length_le
  have h₄ := hp.exact_lower hy hB h₁ (by linarith only [h₃,h₂] : c-a ≤ g.high n*r)
  have h₅ := hq.exact_lower hy hB h₂ (by linarith only [h₃,h₁] : b-c ≤ g.high n*r)
  have ht := g.pos.trans_le (h.long hr)
  have hv : |(endpoint i (p++q):ℝ)-i| ≤ (b-a)/4 := by
    have hv := h.tilt hr
    rw [abs_div,abs_of_pos ht,← mul_div_assoc,div_le_iff₀ ht] at hv
    linarith only [hv,mul_le_mul_of_nonneg_right g.step.factor (abs_nonneg ((endpoint i (p++q):ℝ)-i))]
  obtain ⟨w,hw,hw',hc⟩ := (hy.bounds hB).upper h.toWide (sub_pos.mp ht) h.boxed.start
    h.boxed.finish (g.high_pos n) (by linarith only [h₃,h₁,h₂]) h₃ hv
    (by linarith only [hr.expense,h.length_ge])
  have h₆ := h.best hw hw'
  rw [earned_append a c b] at h₆
  rw [he] at h₄ h₅ hc
  rw [← endpoint_append] at h₅
  linarith only [h₄,h₅,h₆,hc]

end Shell

end Coordinates

end Response

end
end KPZ
