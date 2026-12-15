module

public import KPZ.Response.ShellTrim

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

variable {g : Descent} {d : ComparisonData} {n : ℕ} {r : ℝ≥0}
    {a b t u z x δ B M ε F : ℝ} {S : Set ℝ} {y : Input} {i : ℤ} {w : List Move}

theorem shift_cost : ∃ F : ℝ, 0 < F ∧ ∀ ⦃r : ℝ≥0⦄, 0 < r → angularWidth r ≤ 1/2 →
    ∀ ⦃t u z x δ : ℝ⦄, 0 < t → t/2 ≤ u → 0 < δ → δ*r ≤ t/4 →
      |x-z| ≤ δ*spatialWidth r →
      bill (1/2) u x ≤ F*bill (1/2) t z + δ*beta r := by
  obtain ⟨L,hL,hl⟩ := dilate 4
  refine ⟨L/4,by positivity,?_⟩
  intro r hr ha t u z x δ ht hu hd hq hx
  have hz := div_pos ht (by norm_num : (0:ℝ) < 4)
  have hp := mul_pos hd (NNReal.coe_pos.mpr hr)
  have h₀ := cone_half.bill_decreasing (add_pos hz hp)
    (by linarith only [hu,hq] : t/4+δ*r ≤ u) x
  have h₁ := cone_half.subadd hz hp z (x-z)
  rw [add_sub_cancel] at h₁
  have h₂ : bill (1/2) (t/4) z ≤ L/4*bill (1/2) t z := by
    have h₃ := hl (z/t) (z/(t/4)) (by
      rw [show z/(t/4) = 4*(z/t) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)])
    unfold bill
    linarith only [mul_le_mul_of_nonneg_left h₃ ht.le]
  refine h₀.trans (h₁.trans (add_le_add h₂ ?_))
  have hs : δ*spatialWidth r = δ*r*angularWidth r := by rw [spatialWidth,mul_assoc]
  refine (cone_half.bill_mono hp.le (hx.trans (le_abs_self _))).trans ?_
  rw [hs,bill,mul_div_cancel_left₀ _ hp.ne',Comparison.Shape.inside
    (show |angularWidth r| ≤ 1/2 by rwa [abs_of_pos (angularWidth_pos hr)])]
  have h₄ : loss (angularWidth r) ≤ beta r / (r:ℝ) := loss_width_le (beta_div_pos hr).le
  refine (mul_le_mul_of_nonneg_left h₄ hp.le).trans_eq ?_
  field_simp

structure Small (g : Descent) (d : ComparisonData) (n : ℕ) (B M ε F δ : ℝ) : Prop where
  pos : 0 < δ
  low : δ ≤ g.low n/4
  high : δ ≤ g.high n
  loss : 2*(F*(M*g.rate d^n)+δ) ≤ ε/4
  error : d.budget B*(2*g.high n)^d.γ ≤ ε/8

theorem small (g : Descent) (d : ComparisonData) (hB : 0 ≤ B) (M F : ℝ) (he : 0 < ε) :
    ∃ n : ℕ, ∃ δ : ℝ, Small g d (n+1) B M ε F δ := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (g.rate_pos d).le (g.rate_lt d)).comp
    (tendsto_add_atTop_nat 1)
  have h₁ := (ht.const_mul M).const_mul F
  have h₂ := ht.const_mul (d.budget B*2^d.γ*16^d.γ)
  simp only [mul_zero] at h₁ h₂
  obtain ⟨n,hn,hn'⟩ := ((h₁.eventually (gt_mem_nhds (by positivity : 0 < ε/16))).and
    (h₂.eventually (gt_mem_nhds (by positivity : 0 < ε/8)))).exists
  simp only [Function.comp_apply] at hn hn'
  let δ := min (g.low (n+1)/4) (min (g.high (n+1)) (ε/16))
  have hd : δ ≤ ε/16 := (min_le_right _ _).trans (min_le_right _ _)
  have hl := g.low_pos (n+1)
  have hh := g.high_pos (n+1)
  refine ⟨n,δ,by unfold δ; positivity,min_le_left _ _,(min_le_right _ _).trans (min_le_left _ _),
    by linarith only [hd,hn],?_⟩
  rw [mul_rpow (by norm_num) hh.le]
  have hb := d.budget_pos hB
  linarith only [hn',mul_le_mul_of_nonneg_left (g.high_le d (n+1))
    (by positivity : 0 ≤ d.budget B*2^d.γ)]

end Shell

end Coordinates

end Response

end
end KPZ
