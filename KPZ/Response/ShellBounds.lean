module

public import KPZ.Response.ShellWide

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

structure Bounds (d : ComparisonData) (S : Set ℝ) (y : Input) (r : ℝ≥0) (B C : ℝ) : Prop where
  lower : ∀ ⦃a b⦄, Wide S r a b → ∀ ⦃i w⦄, Segment (read y a b) i w → Boxed r B i w →
    ∀ ⦃u : ℝ⦄, 0 < u → 1 ≤ u*r → b-a ≤ u*r →
      (1-d.ε)*bill (1/2) (u*r) ((endpoint i w:ℝ)-i) + earned a b w ≤ C*u^d.γ*beta r
  upper : ∀ ⦃a b⦄, Wide S r a b → a < b → ∀ ⦃i j⦄, NearZero r B i → NearZero r B j →
    ∀ ⦃u : ℝ⦄, 0 < u → 1 ≤ u*r → b-a ≤ u*r → |(j:ℝ)-i| ≤ (b-a)/4 →
    C*u^d.γ*beta r ≤ (b-a)/2 → ∃ w, Segment (read y a b) i w ∧ endpoint i w = j ∧
      -earned a b w ≤ (1+d.ε)*bill (1/2) (b-a) ((j:ℝ)-i) + C*u^d.γ*beta r

variable {d : ComparisonData} {S : Set ℝ} {y : Input} {D l : ℕ} {r : ℝ≥0}
    {a b A B C K u : ℝ} {i : ℤ} {w : List Move}

theorem Tested.bounds (h : Tested d S y D l) (hl : l+3 < D) (hB : 0 ≤ B) :
    Bounds d S y (dyad l) B (d.budget B) := by
  have h₁ (u : ℝ) (hu : 0 < u) :
      d.error (l+3) l B (u*dyad l) ≤ d.budget B*u^d.γ*beta (dyad l) :=
    (le_mul_of_one_le_left (d.error_pos _ _ hB
      (mul_pos hu (NNReal.coe_pos.mpr (dyad_pos _)))).le factor_ge).trans (d.error_local l hB hu)
  constructor
  · intro a b ha i w hw hm u hu ht hb
    exact (h.lower hl ha.window hw hB (expand_box hB hm) ht hb).trans (h₁ u hu)
  intro a b ha hab i j hi hj u hu ht hb hv hc
  have he := h.estimate hl hB ht ha.left ha.right ha.window.low hab ha.window.high hb
  obtain ⟨w,hw,hw',hcost⟩ := he.connect d.pos.le d.small (expand_site hB hi)
    (expand_site hB hj) hv ((h₁ u hu).trans hc)
  exact ⟨w,hw,hw',hcost.trans (add_le_add le_rfl (d.error_local l hB hu))⟩

def Confined (S : Set ℝ) (y : Input) (r : ℝ≥0) (A B C : ℝ) :=
  ∀ ⦃a b⦄, Wide S r a b → ∀ ⦃i w⦄, Segment (read y a b) i w →
    (NearZero r B i ∨ NearZero r B (endpoint i w)) → -A*beta r ≤ earned a b w →
    Boxed r C i w

theorem local_confinement (hε : d.ε ≤ 1/2) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {S y D l}, Tested d S y D l → l+3 < D →
      Confined S y (dyad l) A B C := by
  obtain ⟨K,hK,h⟩ := confinement hε (le_refl (0:ℝ))
  have h₁ := rpow_nonneg (zero_le_one.trans (d.level_ge 3 0)) d.p
  have h₂ : 1 ≤ K*(1+B+A+(d.level 3 0)^d.p) :=
    one_le_mul_of_one_le_of_one_le hK (by linarith only [h₁,hA,hB])
  refine ⟨8*(K*(1+B+A+(d.level 3 0)^d.p)),by linarith only [h₂],?_⟩
  intro S y D l hy hl a b ha i w hw hi he
  refine shrink_box (zero_le_one.trans h₂) ?_
  rw [← d.level_eight l]
  refine h hy hl ha.window hw hA hB ?_ ?_
  · intro M _ _
    rw [zero_mul,add_zero]
    have h₃ := beta_mono (dyad_pos _) (dyad_mono (Nat.le_add_right l 3))
    linarith only [he,mul_le_mul_of_nonneg_left h₃ hA]
  rcases hi with hi|hi
  · exact ⟨_,visits.start _ _,expand_site hB hi⟩
  exact ⟨_,visits.finish _ _,expand_site hB hi⟩

theorem Bounds.earned_le (h : Bounds d S y r B C) (ha : Wide S r a b)
    (hw : Segment (read y a b) i w) (hm : Boxed r B i w) (hu : 0 < u)
    (ht : 1 ≤ u*r) (hb : b-a ≤ u*r) : earned a b w ≤ C*u^d.γ*beta r :=
  (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr d.small)
    (cone_half.bill_nonneg (zero_le_one.trans ht) _))).trans (h.lower ha hw hm hu ht hb)

end Shell

end Coordinates

end Response

end
end KPZ
