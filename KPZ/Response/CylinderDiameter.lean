module

public import KPZ.Response.CylinderScale
public import KPZ.Calibration.RegularWidth

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Cylinder

open Exposure
open scoped ENNReal

open Calibration Fields Diameter
open Ramp (Prices)

open Band
open Comparison.Endpoint (Except)

variable {a r u : ℝ≥0} {D A H ε L W ρ δ η : ℝ} {P : Prices} {B E : Box} {c : ℤ}

private theorem cut_error (hr : 0 < r) (hu : (u:ℝ) ≤ δ) (ha : a+u*r ≤ r)
    (hρ : 0 < ρ) (hρ' : 10*ρ ≤ 1) (hl : 1 ≤ ρ*spatialWidth r)
    (hw : 11*(ρ*spatialWidth r) ≤ W) (hB : InBand B r c D) (hm : margin r B E)
    (h : ∀ T : Set ℝ, T.Countable →
      Except law (ε/2) (fun y => Control (Band.cuts T) y r c D A H δ ρ))
    (hp : ∀ z : ℤ, law.real {y | three y E r a (a+u*r) ∈ divided P E
      (speed*((a:ℝ)+u*r-a)-(A+2*H)*beta r) L z (radius r ρ)} ≤
        ε / (2*((indices D ρ).card+1))) (he : 0 < ε) :
    ((historyLaw E a).prod (historyLaw E (r-a))).real
      (spread P B (speed*r-A*beta r) L W) ≤ ε := by
  let b := (a:ℝ)+u*r
  let T : Set ℝ := {0,(a:ℝ),b,(r:ℝ)}
  have hab : a ≤ b := le_add_of_nonneg_right (by positivity : 0 ≤ (u:ℝ)*r)
  have hT : T.Countable := by unfold T; simp
  let U := {y | ¬ Control (Band.cuts T) y r c D A H δ ρ}
  let V := fun z : ℤ => {y | three y E r a b ∈ divided P E
    (speed*(b-a)-(A+2*H)*beta r) L (center r c ρ z) (radius r ρ)}
  have h₁ : law.real U ≤ ε/2 := h T hT
  have h₂ : law.real (⋃ j ∈ indices D ρ, V j) ≤ ε/2 := by
    apply le_trans (measureReal_biUnion_finset_le _ _)
    apply le_trans (Finset.sum_le_sum (fun j _ => hp (center r c ρ j)))
    rw [Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_div_iff₀
      (by positivity) (by positivity)]
    linarith only [he]
  have ha₀ : a ≤ r := NNReal.coe_le_coe.mp (hab.trans (NNReal.coe_le_coe.mpr ha))
  rw [← (halves_law ha₀ E).measureReal_preimage
    MeasurableSet.of_discrete.nullMeasurableSet]
  apply le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    ((add_le_add h₁ h₂).trans_eq (add_halves ε)))
  intro y hy
  by_cases hc : Control (Band.cuts T) y r c D A H δ ρ
  · have ha' : Block (Band.cuts T) r a b := by
      refine ⟨subset_cuts _ ?_,subset_cuts _ ?_,subset_cuts _ ?_,subset_cuts _ ?_,
        a.coe_nonneg,hab,NNReal.coe_le_coe.mpr ha⟩ <;> simp [T]
    have hd : b-a ≤ δ*r := by
      rw [show b-a = (u:ℝ)*r by unfold b; ring]
      exact mul_le_mul_of_nonneg_right hu r.coe_nonneg
    obtain ⟨j,hj,hv⟩ := spread_divided ha' hd hc hB hm hr hρ hρ' hl hw hy
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨j,hj,hv⟩)
  exact Or.inl hc

/-- Uniform diameter at one cut.  The prices can couple both faces
of the cylinder.  The tested cut leaves at least a proportion η of
the duration on its forward side. -/
theorem diameter (hD : 0 ≤ D) (A : ℝ) (hη : 0 < η) (hW : 0 < W) (he : 0 < ε) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ r : ℝ≥0 in atTop, ∀ a : ℝ≥0, (a:ℝ)+η*r ≤ r →
    ∀ c B E, InBand B r c D → margin r B E → ∀ (P : Prices) (L : ℝ), L ≤ σ*beta r →
      ((historyLaw E a).prod (historyLaw E (r-a))).real
        (spread P B (speed*r-A*beta r) L (W*spatialWidth r)) ≤ ε := by
  let ρ := min (1/10) (W/11)
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hρ' : 10*ρ ≤ 1 := by linarith only [show ρ ≤ 1/10 from min_le_left _ _]
  have h₁ : 11*ρ ≤ W := by linarith only [show ρ ≤ W/11 from min_le_right _ _]
  obtain ⟨H,δ,hH,hδ,hδ',h⟩ := control_probability hD A hρ (half_pos he)
  let u : ℝ≥0 := ⟨min δ η,(lt_min hδ hη).le⟩
  have hu : 0 < u := lt_min hδ hη
  have hu' : u ≤ 1 := NNReal.coe_le_coe.mp ((min_le_left δ η).trans hδ')
  have h₂ : 0 < ε / (2*((indices D ρ).card+1)) := by positivity
  obtain ⟨σ,hσ,hg⟩ := strip_scale hu hu' hρ (by linarith only [hρ']) h₂ A H
  refine ⟨σ,hσ,?_⟩
  filter_upwards [eventually_gt_atTop 0,h,hg,((spatialWidth_tendsto beta_growth).const_mul_atTop
    hρ).eventually_ge_atTop 1] with r hr hh ht hw a ha c B E hB hE P L hL
  have ha' : a+u*r ≤ r := NNReal.coe_le_coe.mp ((add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (min_le_right δ η) r.coe_nonneg)).trans ha)
  exact cut_error hr (min_le_left δ η) ha' hρ hρ' hw
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h₁ (spatialWidth_pos hr).le)
    hB hE (hh c) (fun z => ht a ha' P E z L hL) he

end Cylinder

end Coordinates

end Response

end
end KPZ
