module

public import KPZ.Response.HorizonCenter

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

variable {g : Descent} {d : ComparisonData} {S : Set ℝ} {y : Input} {D l : ℕ}
    {c : Center} {N : ℝ≥0} {a b τ L : ℝ} {x i : ℤ} {w p : List Move}
    {A : Constants d g} {J : Prizes} {μ : Modulus}

theorem Horizon.inner (h : Horizon d S y D l c N) (hw : Candidate S y l c N x w)
    (he : d.ε = g.ε) (hg : A.Gentle l) (hd : Covers g D N) (hN : 32*(dyad l:ℝ) ≤ N)
    (ha : Wide S (dyad l) a b) (hp : Part y (-c.2) a b (N-c.2) x w i p) :
    Boxed (dyad l) A.radius i p ∧ |earned a b p| ≤ A.radius*beta (dyad l) := by
  have ht := h.central g
  have hk := hd.index (l := l) (j := 0) (by rw [g.stage_zero]; linarith only [hN])
  have hv : Interior S c N a b := ⟨ha.left,ha.right,ht.start.trans ha.low,ha.time,
    ha.high.trans ht.stop⟩
  obtain ⟨j,f,t,h₀,hf,rfl,hq⟩ := h.extend hv hp ht.toInterior ha.low ha.high
  have hc := h.central_estimate hw he hg hd hN h₀
  obtain ⟨h₁,h₂⟩ := pieces hc.boxed
  obtain ⟨h₃,h₄⟩ := pieces h₁
  rw [endpoint_append] at h₂
  have h₅ := h.central_cap hk
    (ht.window.sub ht.left ha.left le_rfl ha.low (ha.time.trans ha.high)) hf h₃
  have h₆ := h.central_cap hk
    (ht.window.sub ha.right ht.right (ha.low.trans ha.time) ha.high le_rfl) hq h₂
  have h₇ := h.central_cap hk
    (ht.window.sub ha.left ha.right ha.low ha.time ha.high) hp.middle h₄
  have h₈ := hc.upper
  rw [earned_append _ b _,earned_append _ a b,A.center_budget] at h₈
  have h₉ := hc.shape
  rw [zero_add] at h₉
  have h₁₀ := mul_le_mul_of_nonneg_right d.small
    (cone_half.bill_nonneg (sub_nonneg.mpr ht.time) ((endpoint j (f++p++t):ℝ)-j))
  have h₁₁ : |earned a b p| ≤ A.price * beta (g.stage l 0) := by
    rw [abs_le]
    refine ⟨?_,h₇.trans (mul_le_mul_of_nonneg_right A.price_ge (beta_pos _).le)⟩
    unfold Constants.price
    linarith only [h₅,h₆,h₈,h₉,h₁₀]
  refine ⟨A.central_box h₄,h₁₁.trans ?_⟩
  have h₁₂ := (dyad_factor (g.index_ge l 0) (g.stage_zero l)).1
  unfold Constants.radius
  linarith only [mul_le_mul_of_nonneg_left h₁₂ A.price_pos.le,beta_pos (dyad l),
    mul_pos (A.size_pos 0 0) (beta_pos (dyad l))]

theorem Horizon.global (h : Horizon d S y D l c N)
    (he : d.ε = g.ε) (hg : A.Gentle l) (hd : Covers g D N) (hN : 32*(dyad l:ℝ) ≤ N)
    (hμ : A.radius ≤ μ.C 1)
    (hm : ∀ ⦃ε⦄, τ ≤ ε → Motion S y (dyad l) A.radius A.radius ε (μ.δ 1 ε))
    (hJ : Maximal J N c y L) : Geometry.Global S y c N (dyad l) τ μ J := by
  constructor
  · intro i w hw hv
    obtain ⟨j,p,hp,hp'⟩ := h.restricted (candidate hJ hw hv) he hg hd hN
    exact ⟨j,p,hp,hp'.mono (dyad_pos _) hμ⟩
  · intro i w hw hv a ha b hb h₁ h₂ h₃ x p hp
    exact (h.inner (candidate hJ hw hv) he hg hd hN ⟨ha,hb,h₁,h₂,h₃⟩ hp).2.trans
      (mul_le_mul_of_nonneg_right hμ (beta_pos _).le)
  intro ε hε _ i w hw hv a ha b hb h₁ h₂ h₃ ht x p hp
  have hu : Wide S (dyad l) a b := ⟨ha,hb,h₁,h₂,h₃⟩
  obtain ⟨h₄,h₅⟩ := h.inner (candidate hJ hw hv) he hg hd hN hu hp
  exact hm hε hu ht hp.middle h₄ (by rw [neg_mul]; exact (abs_le.mp h₅).1)

end Shell

end Coordinates

end Response

end
end KPZ
