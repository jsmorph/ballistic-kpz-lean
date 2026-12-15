module

public import KPZ.Response.AnnulusError
public import KPZ.Comparison.Motion.Descent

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

/-- Three cuts on one path, with the slack charged to their union. -/
structure Arc (r : ℝ≥0) (a b d : ℝ) (i j k : ℤ) (y : Input) : Prop where
  first : passageScore i j (read y a b) ≠ ⊥
  last : passageScore j k (read y b d) ≠ ⊥
  slack : Q0 (duration a b) i j (read y a b) + Q0 (duration b d) j k (read y b d) ≤
    Q0 (duration a d) i k (read y a d) + beta r

variable {r t : ℝ≥0} {a b d C p L E Y : ℝ} {i j k x : ℤ} {y : Input} {S : Set ℝ}

namespace Ratio

variable (g : Ratio)

theorem bill_bound (h : Arc r a b d i j k y) (hab : a < b) (hbd : b < d)
    (hd : d-a = (g.K+1)*(d-b))
    (hm : g.A*|((k:ℝ)-i)/(d-a)| ≤ 1/2)
    (hz : g.A*|((k:ℝ)-i)/(d-a)| ≤ |((k:ℝ)-j)/(d-b)|)
    (h₁ : Estimate (1/2) g.ε (duration a b) L E i j (read y a b))
    (h₂ : Estimate (1/2) g.ε (duration b d) L E j k (read y b d))
    (h₃ : Estimate (1/2) g.ε (duration a d) L E i k (read y a d)) :
    bill (1/2) (d-b) ((k:ℝ)-j) ≤ 4*(3*E+beta r) := by
  have hd' := hab.trans hbd
  have hm' : |(k:ℝ)-i| ≤ 1/2 * duration a d := by
    rw [span hd'.le,← div_le_iff₀ (sub_pos.mpr hd'),← abs_of_pos (sub_pos.mpr hd'),← abs_div]
    exact (le_mul_of_one_le_left (abs_nonneg _) (by linarith only [g.step.factor] : 1 ≤ g.A)).trans hm
  have hf := h₁.lower h.first
  have hl := h₂.lower h.last
  have hu := h₃.upper hm'
  rw [span hab.le] at hf
  rw [span hbd.le] at hl
  rw [span hd'.le] at hu
  have hg := g.step.gap (sub_pos.mpr hbd) hd hm hz
  rw [show d-a-(d-b)=b-a by ring,show (k:ℝ)-i-(k-j)=j-i by ring] at hg
  linarith only [hf,hl,hu,hg,h.slack]

theorem distance_bound (hr : 1 ≤ r) (hp : 0 < p) (hC : 0 < C)
    (hY : 1 ≤ Y) (hL : 1 ≤ L) (hl : Radial (1/2) L)
    (hd : 0 < d) (hd' : d ≤ g.K*(r:ℝ))
    (hb : bill (1/2) d ((k:ℝ)-j) ≤ 4*(3*(C*Y^p*beta (g.K*(g.K*r)))+beta r)) :
    distanceAt (g.K*r) j k ≤ L*(1+4*(3*C*g.K+1))*Y^p := by
  have hr' := zero_lt_one.trans_le hr
  have hk := hr'.trans_le (g.le r)
  have ht : d ≤ (g.K*r:ℝ≥0) := by simpa using hd'
  have hh := (Band.cone_half.bill_decreasing hd ht ((k:ℝ)-j)).trans hb
  have hv := one_le_rpow hY hp.le
  have h₁ := mul_le_mul_of_nonneg_left (g.upper hk).1 (by positivity : 0 ≤ C*Y^p)
  have h₂ := (beta_mono hr' (g.le r)).trans (le_mul_of_one_le_left (beta_pos _).le hv)
  have h₃ : bill (1/2) (g.K*r:ℝ≥0) ((k:ℝ)-j)/beta (g.K*r) ≤ 4*(3*C*g.K+1)*Y^p := by
    rw [div_le_iff₀ (beta_pos _)]
    linarith only [hh,h₁,h₂]
  refine (hl _ (hr.trans (g.le r)) ((k:ℝ)-j)).trans ?_
  rw [mul_assoc L]
  exact mul_le_mul_of_nonneg_left (by linarith only [h₃,hv]) (zero_le_one.trans hL)

end Ratio

end Annulus

end Coordinates

end Response

end
end KPZ
