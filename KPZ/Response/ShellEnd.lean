module

public import KPZ.Response.ShellStrip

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
    {a b c t B M : ℝ} {S : Set ℝ} {y : Input} {i : ℤ} {w p q : List Move}

theorem Strip.sizes (h : Strip g d n S y r B M a b i w)
    (hr : g.Ready d n B r) (ht : b-a = g.K*t) :
    1 ≤ t ∧ t ≤ b-a-t ∧ g.low (n+1)*r ≤ t ∧ t ≤ g.high (n+1)*r := by
  have h₁ : 1 ≤ t := le_of_mul_le_mul_left (by simpa using ((h.long hr).trans_eq ht)) g.pos
  have h₂ := mul_le_mul_of_nonneg_right g.big (zero_le_one.trans h₁)
  refine ⟨h₁,by linarith only [h₂,ht],?_,?_⟩
  · have h₃ := h.length_ge
    rw [Descent.low] at h₃
    rw [Descent.low,g.fraction_succ]
    have hk := g.pos
    field_simp
    linarith only [h₃,ht]
  have h₃ := h.length_le
  rw [Descent.high] at h₃
  rw [Descent.high,g.fraction_succ]
  have hk := g.pos
  field_simp
  linarith only [h₃,ht]

theorem Strip.front (h : Strip g d n S y r B M a b i (p++q))
    (hy : Test d S y r) (he : d.ε = g.ε) (hr : g.Ready d n B r) (hB : 0 ≤ B)
    (hm : 0 ≤ M) (hM : 24*d.budget B*16^d.γ ≤ M)
    (hc : c ∈ S) (ht : b-a = g.K*(c-a))
    (hp : Segment (read y a c) i p) (hq : Segment (read y c b) (endpoint i p) q) :
    Strip g d (n+1) S y r B M a c i p := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.sizes hr ht
  have h₀ : 1 ≤ b-c := by linarith only [h₁,h₂]
  obtain ⟨hp',hq'⟩ := h.toOptimal.split hy.sampled hc (by linarith only [h₁])
    (by linarith only [h₀]) hp hq
  refine ⟨hp',h₃,h₄,g.halve (zero_lt_one.trans_le h₁) ht (h.tilt hr)
    (E := 3*(d.budget B*g.high n^d.γ)*beta r) ?_ ?_ ?_⟩
  · rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]
    exact h.compare hy he hr hB hp' hq' h₁ h₀
  · exact h.bound.trans ((mul_le_mul_of_nonneg_right (g.half d n M hm)
      (beta_pos r).le).trans_eq (by ring))
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
    (g.error_le d n hB hM) (beta_pos r).le)

theorem Strip.back (h : Strip g d n S y r B M a b i (p++q))
    (hy : Test d S y r) (he : d.ε = g.ε) (hr : g.Ready d n B r) (hB : 0 ≤ B)
    (hm : 0 ≤ M) (hM : 24*d.budget B*16^d.γ ≤ M)
    (hc : c ∈ S) (ht : b-a = g.K*(b-c))
    (hp : Segment (read y a c) i p) (hq : Segment (read y c b) (endpoint i p) q) :
    Strip g d (n+1) S y r B M c b (endpoint i p) q := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.sizes hr ht
  have h₀ : 1 ≤ c-a := by linarith only [h₁,h₂]
  obtain ⟨hp',hq'⟩ := h.toOptimal.split hy.sampled hc (by linarith only [h₀])
    (by linarith only [h₁]) hp hq
  refine ⟨hq',h₃,h₄,?_⟩
  rw [← endpoint_append]
  refine g.halve (zero_lt_one.trans_le h₁) ht (h.tilt hr)
    (E := 3*(d.budget B*g.high n^d.γ)*beta r) ?_ ?_ ?_
  · rw [sub_sub_sub_cancel_left,sub_sub_sub_cancel_left,add_comm (bill _ _ _)]
    exact h.compare hy he hr hB hp' hq' h₀ h₁
  · exact h.bound.trans ((mul_le_mul_of_nonneg_right (g.half d n M hm)
      (beta_pos r).le).trans_eq (by ring))
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
    (g.error_le d n hB hM) (beta_pos r).le)

end Shell

end Coordinates

end Response

end
end KPZ
