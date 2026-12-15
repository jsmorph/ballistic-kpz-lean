module

public import KPZ.Response.ShellCompact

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

variable {d : ComparisonData} {r : ℝ≥0} {a b A B C u ε : ℝ} {S : Set ℝ} {y : Input}
    {i : ℤ} {w : List Move}

theorem Compact.boxed (h : Compact S y r B A C) (ha : Wide S r a b)
    (hw : Segment (read y a b) i w) (hi : NearZero r B i ∨ NearZero r B (endpoint i w))
    (he : -B*beta r ≤ earned a b w) : Boxed r C i w :=
  h.range ha hw hi (le_trans (mul_le_mul_of_nonneg_right (by linarith only [h.le])
    (beta_pos r).le) he)

theorem Compact.inside (h : Compact S y r B A C) : B ≤ C := by
  linarith only [h.le,h.large]

theorem cheap_loop (h : Test d S y r) (ha : Wide S r a b) (hab : a < b)
    (hB : 0 ≤ B) (hi : NearZero r B i) (hu : 0 < u) (ht : 1 ≤ u*r) (hb : b-a ≤ u*r)
    (he : (1+2*speed)*d.budget B*u^d.γ ≤ ε) :
    ∃ w, Segment (read y a b) i w ∧ endpoint i w = i ∧ -ε*beta r ≤ earned a b w := by
  have h₀ := mul_le_mul_of_nonneg_right he (beta_pos r).le
  have h₁ := d.budget_pos hB
  have h₂ := beta_pos r
  have h₃ : 0 < d.budget B*u^d.γ*beta r := by positivity
  rcases le_total (d.budget B*u^d.γ*beta r) ((b-a)/2) with hl|hl
  · obtain ⟨w,hw,hw',he⟩ := (h.bounds hB).upper ha hab hi hi hu ht hb
      (by simpa using (by linarith only [hab] : 0 ≤ (b-a)/4)) hl
    rw [sub_self,cone_half.bill_zero] at he
    exact ⟨w,hw,hw',by linarith only [h₀,he,mul_pos speed_pos h₃]⟩
  obtain ⟨w,hw,hw',_⟩ := h.sampled.best ha.left ha.right ha.time
    (wait_reaches h.sampled ha.left ha.right i)
  refine ⟨w,hw,hw',?_⟩
  unfold earned
  linarith only [h₀,h₃,mul_le_mul_of_nonneg_left hl speed_pos.le,Nat.cast_nonneg (α := ℝ) (score w)]

structure Brief (S : Set ℝ) (y : Input) (r : ℝ≥0) (B C ε u : ℝ) : Prop where
  short : ∀ ⦃a b⦄, Wide S r a b → b-a ≤ u*r →
    ∀ ⦃i w⦄, Segment (read y a b) i w →
    NearZero r B i ∨ NearZero r B (endpoint i w) → earned a b w ≤ ε*beta r
  motion : ∀ ⦃a b⦄, Wide S r a b → b-a ≤ u*r →
    ∀ ⦃i w⦄, Segment (read y a b) i w →
    NearZero r B i ∨ NearZero r B (endpoint i w) → -B*beta r ≤ earned a b w →
    |(endpoint i w:ℝ)-i| ≤ ε*spatialWidth r
  loop : ∀ ⦃a⦄, Wide S r (-a) a → 0 < a → a ≤ u*r →
    ∀ ⦃i⦄, NearZero r B i → Connect y r C (-a) a i i (-ε*beta r)

theorem brief (hε : d.ε ≤ 1/2) (hB : 1 ≤ B) (hA : B ≤ A) (hC : A+1 ≤ C)
    (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ u : ℝ, 0 < u ∧ ∀ᶠ r : ℝ≥0 in atTop, ∀ {S y}, Test d S y r →
      Compact S y r B A C → Brief S y r B C ε u := by
  have h₀ := zero_le_one.trans hB
  have h₁ : 0 ≤ C := by linarith only [h₀,hA,hC]
  obtain ⟨v,hv,_,hv'⟩ := small_error d (d.budget C) he
  obtain ⟨p,hp,_,hp'⟩ := small_error d ((1+2*speed)*d.budget B) he
  obtain ⟨s,hs,hs'⟩ := motion hε B h₁ he
  let u := min v (min (p/2) s)
  have h₂ : u ≤ v := min_le_left _ _
  have h₃ : u ≤ p/2 := (min_le_right _ _).trans (min_le_left _ _)
  have h₄ : u ≤ s := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨u,by unfold u; positivity,?_⟩
  filter_upwards [duration_ge hv,duration_ge hp,hs'] with r ht hr hm S y hy hc
  have hb := beta_pos r
  constructor
  · intro a b ha hl i w hw hi
    rcases le_total (earned a b w) 0 with h|h
    · exact h.trans (mul_pos he hb).le
    have h₅ := hc.boxed ha hw hi ((mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h₀) hb.le).trans h)
    exact ((hy.bounds h₁).earned_le ha hw h₅ hv ht
      (hl.trans (mul_le_mul_of_nonneg_right h₂ r.coe_nonneg))).trans
        (mul_le_mul_of_nonneg_right hv' hb.le)
  · intro a b ha hl i w hw hi h
    exact hm hy ha (hl.trans (mul_le_mul_of_nonneg_right h₄ r.coe_nonneg))
      hw (hc.boxed ha hw hi h) h
  intro a ha h hl i hi
  obtain ⟨w,hw,hw',hw''⟩ := cheap_loop hy ha (by linarith only [h]) h₀ hi hp hr
    (by linarith only [hl,mul_le_mul_of_nonneg_right h₃ r.coe_nonneg]) hp'
  exact ⟨w,hw,hw',hw'',hc.boxed ha hw (.inl hi)
    ((mul_le_mul_of_nonneg_right (neg_le_neg (he'.trans hB)) hb.le).trans hw'')⟩

end Shell

end Coordinates

end Response

end
end KPZ
