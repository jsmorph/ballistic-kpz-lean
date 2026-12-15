module

public import KPZ.Response.ShellDescent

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

structure Optimal (S : Set ℝ) (y : Input) (r : ℝ≥0) (B a b : ℝ) (i : ℤ) (w : List Move) : Prop
    extends Wide S r a b where
  path : Segment (read y a b) i w
  boxed : Boxed r B i w
  best : ∀ ⦃v⦄, Segment (read y a b) i v → endpoint i v = endpoint i w →
    earned a b v ≤ earned a b w

variable {d : ComparisonData} {r : ℝ≥0} {a b c A B C u : ℝ} {S : Set ℝ} {y : Input}
    {i j : ℤ} {w p q : List Move}

theorem optimal (h : Test d S y r) (hc : Compact S y r B A C)
    (ha : Wide S r a b) (ht : (r:ℝ)/32 ≤ b-a) (hi : NearZero r B i) (hj : NearZero r B j) :
    ∃ w, Optimal S y r C a b i w ∧ endpoint i w = j ∧ -A*beta r ≤ earned a b w := by
  obtain ⟨v,hv,hv',he,_⟩ := hc.join ha ht hi hj
  have hs := h.sampled
  have h₁ := hs.cost ha.left ha.right ha.time hv hv'
  obtain ⟨w,hw,hw',h₂⟩ := hs.best ha.left ha.right ha.time h₁.1
  subst j
  have h₃ : -A*beta r ≤ earned a b w := by linarith only [h₁.2,he,h₂]
  refine ⟨w,⟨ha,hw,hc.range ha hw (.inl hi) (by linarith only [h₃,beta_pos r]),?_⟩,hw',h₃⟩
  intro u hu hu'
  linarith only [h₂,(hs.cost ha.left ha.right ha.time hu (hu'.trans hw')).2]

theorem Optimal.split (h : Optimal S y r B a b i (p++q)) (hy : Sampled S y)
    (hc : c ∈ S) (h₁ : a ≤ c) (h₂ : c ≤ b) (hp : Segment (read y a c) i p)
    (hq : Segment (read y c b) (endpoint i p) q) :
    Optimal S y r B a c i p ∧ Optimal S y r B c b (endpoint i p) q := by
  obtain ⟨hp',hq'⟩ := pieces h.boxed
  refine ⟨⟨h.toWide.sub h.left hc le_rfl h₁ h₂,hp,hp',?_⟩,
    ⟨h.toWide.sub hc h.right h₁ h₂ le_rfl,hq,hq',?_⟩⟩
  · intro v hv he
    have hz := hy.concat h.left hc h.right h₁ h₂ hv (show Segment (read y c b) (endpoint i v) q by
      rwa [he])
    have hm := h.best hz (by simp only [endpoint_append,he])
    rwa [earned_append a c b,earned_append a c b,add_le_add_iff_right] at hm
  intro v hv he
  have hz := hy.concat h.left hc h.right h₁ h₂ hp hv
  have hm := h.best hz (by simp only [endpoint_append,he])
  rwa [earned_append a c b,earned_append a c b,add_le_add_iff_left] at hm

theorem Optimal.exact_lower (h : Optimal S y r B a b i w) (hy : Test d S y r)
    (hB : 0 ≤ B) (ht : 1 ≤ b-a) (hb : b-a ≤ u*r) :
    (1-d.ε)*bill (1/2) (b-a) ((endpoint i w:ℝ)-i) + earned a b w ≤
      d.budget B*u^d.γ*beta r := by
  have hr := NNReal.coe_pos.mpr hy.positive
  have hu := div_pos (zero_lt_one.trans_le ht) hr
  have h₁ := div_mul_cancel₀ (b-a) hr.ne'
  have h₂ := (hy.bounds hB).lower h.toWide h.path h.boxed hu (ht.trans_eq h₁.symm) h₁.ge
  rw [h₁] at h₂
  exact h₂.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (rpow_le_rpow hu.le ((div_le_iff₀ hr).mpr hb) d.decay.le)
      (d.budget_pos hB).le) (beta_pos r).le)

end Shell

end Coordinates

end Response

end
end KPZ
