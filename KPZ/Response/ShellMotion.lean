module

public import KPZ.Response.ShellAngles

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

def Test (d : ComparisonData) (S : Set ℝ) (y : Input) (r : ℝ≥0) :=
  ∃ l D, r = dyad l ∧ Tested d S y D l ∧ l+3 < D

variable {d : ComparisonData} {r : ℝ≥0} {a b A B C u ε : ℝ} {S : Set ℝ} {y : Input}

theorem Test.bounds (h : Test d S y r) (hB : 0 ≤ B) : Bounds d S y r B (d.budget B) := by
  obtain ⟨_,_,rfl,h,hl⟩ := h
  exact h.bounds hl hB

theorem Test.sampled (h : Test d S y r) : Sampled S y := by
  obtain ⟨_,_,_,h,_⟩ := h
  exact h.toSampled

theorem Test.large (h : Test d S y r) : 1 ≤ (r:ℝ) := by
  obtain ⟨l,_,rfl,_,_⟩ := h
  exact_mod_cast dyad_ge l

theorem Test.positive (h : Test d S y r) : 0 < r :=
  NNReal.coe_pos.mp (zero_lt_one.trans_le h.large)

theorem confined (hε : d.ε ≤ 1/2) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {S y r}, Test d S y r → Confined S y r A B C := by
  obtain ⟨C,hC,h⟩ := local_confinement hε hA hB
  refine ⟨C,hC,?_⟩
  rintro S y r ⟨l,D,rfl,hy,hl⟩
  exact h hy hl

theorem small_error (d : ComparisonData) (C : ℝ) (hε : 0 < ε) :
    ∃ u : ℝ, 0 < u ∧ u ≤ 1 ∧ C*u^d.γ ≤ ε := by
  have h := (Real.continuousAt_rpow_const (x := (0:ℝ)) (q := d.γ)
    (.inr d.decay.le)).tendsto.const_mul C
  rw [zero_rpow d.decay.ne',mul_zero] at h
  obtain ⟨u,hu,h₀,h₁⟩ := ((show ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u from self_mem_nhdsWithin).and
    (((eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds).and
      ((h.eventually (gt_mem_nhds hε)).filter_mono nhdsWithin_le_nhds))).exists
  exact ⟨u,hu,h₀.le,h₁.le⟩

def Motion (S : Set ℝ) (y : Input) (r : ℝ≥0) (A B ε u : ℝ) :=
  ∀ ⦃a b⦄, Wide S r a b → b-a ≤ u*r → ∀ ⦃i w⦄, Segment (read y a b) i w →
    Boxed r B i w → -A*beta r ≤ earned a b w → |(endpoint i w:ℝ)-i| ≤ ε*spatialWidth r

theorem motion (hε : d.ε ≤ 1/2) (A : ℝ) (hB : 0 ≤ B) (he : 0 < ε) :
    ∃ u : ℝ, 0 < u ∧ ∀ᶠ r : ℝ≥0 in atTop,
      ∀ {S y}, Test d S y r → Motion S y r A B ε u := by
  obtain ⟨u,hu,hu',h⟩ := fast_cost (2*(A+d.budget B)+1) he
  refine ⟨u,hu,?_⟩
  filter_upwards [h,duration_ge hu] with r hh ht S y hy a b ha hb i w hw hm he
  by_contra! h₀
  have h₁ := (hy.bounds hB).lower ha hw hm hu ht hb
  have h₂ := mul_le_mul_of_nonneg_right hε (cone_half.bill_nonneg (zero_le_one.trans ht)
    ((endpoint i w:ℝ)-i))
  have h₃ := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (d.budget_pos hB).le
    (rpow_le_one hu.le hu' d.decay.le)) (beta_pos r).le
  linarith only [h₁,h₂,h₃,he,hh h₀.le,beta_pos r]

end Shell

end Coordinates

end Response

end
end KPZ
