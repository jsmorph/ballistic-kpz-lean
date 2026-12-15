module

public import KPZ.Response.CylinderMesh
public import KPZ.Gain.Theorem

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

variable {n : ℕ} {t r : ℝ≥0} {A D ε Z L W c q d : ℝ} {P : Prices} {E B : Box}

def disjointPaths (P : Prices) (B : Box) (Z L : ℝ) : Set History :=
  {v | ∃ x w y u, Near P v L x w ∧ inside B x w ∧ Z ≤ score w ∧
    Near P v L y u ∧ inside B y u ∧ Z ≤ score u ∧ ¬Meets x w y u v}

private theorem split_miss (n : ℕ) (P : Prices) (B : Box) (Z L W : ℝ) :
    joined ⁻¹' disjointPaths P B Z L ⊆ wide (n := n) P B Z (2*L) W ∪ avoids P B Z L W := by
  rintro v ⟨x,w,y,u,hx,h₁,h₂,hy,h₃,h₄,h⟩
  refine or_iff_not_imp_left.mpr fun hn => ⟨not_not.mp hn,?_⟩
  obtain ⟨f,hf,rfl⟩ := path_follows hx.path
  obtain ⟨g,hg,rfl⟩ := path_follows hy.path
  obtain ⟨p,hp,hp'⟩ := hx.high
  obtain ⟨q,hq,hq'⟩ := hy.high
  exact ⟨x,f,y,g,⟨hf,h₁,h₂,p,hp,sub_le_iff_le_add.mpr hp'⟩,
    ⟨hg,h₃,h₄,q,hq,sub_le_iff_le_add.mpr hq'⟩,h⟩

theorem panel_gain (q : ℝ) (hc : 0 < c) (he : 0 < ε) (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ t : ℝ≥0 in atTop,
      exp (q / beta t * (A * beta (n*t)) - n*c) * 2 ≤ ε := by
  obtain ⟨γ,hγ,_,hg⟩ := scale_gain angular_contraction
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have h₁ := (tendsto_rpow_atTop hγ).comp ht
  have h₂ := tendsto_exp_neg_atTop_nhds_zero.comp (ht.atTop_mul_const (half_pos hc))
  filter_upwards [eventually_gt_atTop 0,h₁.eventually_ge_atTop (8*q*A/c),
    h₂.eventually_le_const (half_pos he)] with n hn h hh
  filter_upwards [hg,eventually_gt_atTop 0] with t h₃ ht
  have h₄ := (h₃ (n*t) (le_mul_of_one_le_left t.coe_nonneg (by exact_mod_cast hn))).2
  rw [NNReal.coe_mul,NNReal.coe_natCast,mul_div_cancel_right₀ _
    (NNReal.coe_pos.mpr ht).ne'] at h₄
  have hl : 8*q*A ≤ (n:ℝ)^γ*c := (div_le_iff₀ hc).mp h
  have hu : exp (-((n:ℝ)*(c/2))) ≤ ε/2 := hh
  apply (mul_le_mul_of_nonneg_right (exp_monotone ?_) (by norm_num : (0:ℝ) ≤ 2)).trans
    ((mul_le_mul_of_nonneg_right hu (by norm_num)).trans_eq (div_mul_cancel₀ _ (by norm_num)))
  rw [sub_le_iff_le_add,div_mul_eq_mul_div,div_le_iff₀ (beta_pos _)]
  linarith only [mul_le_mul_of_nonneg_right h₄ hc.le,
    mul_le_mul_of_nonneg_right hl (beta_pos (n*t)).le]

theorem panels_bound (ht : 0 < t) (hr : r = n*t) (hf : Fresh d q c t)
    (hq : 0 < q) (hl : 0 < L) (hd : 3*W ≤ d*spatialWidth t)
    (hg : exp (q / beta t * (A * beta r) - n*c)*2 ≤ ε/2)
    (hn : 0 < n) (h : ∀ a : ℝ≥0, a+t ≤ r →
      ((historyLaw E a).prod (historyLaw E (r-a))).real
        (spread P B (speed*r-A*beta r) (2*L) W) ≤ ε/(2*n)) :
    (historyLaw E r).real (disjointPaths P B (speed*r-A*beta r) L) ≤ ε := by
  have hw := wide_probability ht hr h
  have h₁ : (n:ℝ)*(speed*t) - A*beta r ≤ speed*r-A*beta r := by
    rw [hr,NNReal.coe_mul,NNReal.coe_natCast]
    exact le_of_eq (by ring)
  have h₂ := (avoidance ht hf hq hl h₁ hd P E B).trans hg
  have hh := joined_law E t n
  rw [← hr] at hh
  rw [← hh.measureReal_preimage MeasurableSet.of_discrete.nullMeasurableSet]
  apply (measureReal_mono (split_miss n _ _ _ _ W)).trans
  apply (measureReal_union_le _ _).trans
  apply (add_le_add hw h₂).trans
  exact le_of_eq (by field_simp; ring)

/-- Uniform meeting on a whole interval for high paths in a bounded
region, with arbitrary bounded face prices. -/
theorem meeting (hD : 0 ≤ D) (A : ℝ) (he : 0 < ε) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ r : ℝ≥0 in atTop, ∀ c B E, InBand B r c D →
    margin r B E → ∀ (P : Prices) (L : ℝ), 0 < L → L ≤ σ*beta r →
      (historyLaw E r).real (disjointPaths P B (speed*r-A*beta r) L) ≤ ε := by
  obtain ⟨d,q,c,hd,hq,hc,hf⟩ := fresh beta_growth beta_upper_growth
    (local_of_growth angular_contraction Centered.tail beta_growth (by norm_num))
  obtain ⟨n,hn,hg⟩ := ((eventually_gt_atTop 0).and (panel_gain q hc (half_pos he) A)).exists
  let u := (n:ℝ≥0)⁻¹
  have hu : 0 < u := by unfold u; positivity
  have hu' : u ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn)
  have hu₀ := NNReal.coe_pos.mpr hu
  obtain ⟨σ,hσ,h⟩ := diameter hD A hu₀ (by positivity : 0 < d*(u:ℝ)/3)
    (by positivity : 0 < ε/(2*n))
  have ht : Tendsto (fun r : ℝ≥0 => u*r) atTop atTop := tendsto_id.const_mul_atTop hu
  refine ⟨σ/2,half_pos hσ,?_⟩
  filter_upwards [eventually_gt_atTop 0,ht.eventually hf,ht.eventually hg,h]
    with r hr h₁ h₂ h₃ z B E hB hE P L hL hl
  have h₄ : r = n*(u*r) := by
    unfold u
    rw [← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
  have hw : 3*(d*(u:ℝ)/3*spatialWidth r) ≤ d*spatialWidth (u*r) := by
    linarith only [mul_le_mul_of_nonneg_left (scale hr hu hu').1 hd.le]
  apply panels_bound (mul_pos hu hr) h₄ h₁ hq hL hw (by rwa [← h₄] at h₂) hn
  intro a ha
  exact h₃ a (NNReal.coe_le_coe.mpr ha) z B E hB hE P _ (by linarith only [hl])

end Cylinder

end Coordinates

end Response

end
end KPZ
