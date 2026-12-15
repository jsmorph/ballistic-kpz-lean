module

public import KPZ.Profiles.Cost

@[expose] public section

namespace KPZ.Profiles

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Equilibrium Fields Intervals Response
variable {ρ : ProbabilityMeasure Profile} {s t : ℝ≥0} {m n k : ℕ}
  {x y j : ℤ} {a b c₀ C A D R L p q η ε δ u v : ℝ}

open Interpolation Set
open KPZDirectedLandscape KPZDirectedLandscape.FieldProbability
variable {α d h l r u₁ u₂ : ℝ} {i : ℤ} {p₀ : ℝ≥0∞} {κ : ℕ → ℕ} {ν : FieldLaw}

open scoped Intrinsic
variable {σ : LineLaw} {A₀ W₀ : Curve} {τ : Time}

open Comparison.Endpoint Comparison.Shape
variable {f : Line} {z z₁ z₂ : ℝ}

namespace CostLimit

variable (hd : CostLimit κ f)
include hd

theorem atPoint (z : ℝ) : Tendsto (fun j => cost (κ j) z) atTop (𝓝 (f z)) :=
  ((continuous_eval_const z).tendsto _).comp hd

theorem zero : f 0 = 0 :=
  tendsto_nhds_unique (hd.atPoint 0) (tendsto_const_nhds.congr'
    (Eventually.of_forall fun _ => (cost_zero _).symm))

theorem unit (hk : Tendsto κ atTop atTop) : f 1 = 1 :=
  tendsto_nhds_unique (hd.atPoint 1) (tendsto_const_nhds.congr'
    ((hk.eventually cost_unit).mono fun _ h => h.symm))

theorem nonneg (z : ℝ) : 0 ≤ f z :=
  ge_of_tendsto (hd.atPoint z) (Eventually.of_forall fun _ => cost_nonneg _ _)

theorem radial (z : ℝ) : f |z| = f z :=
  tendsto_nhds_unique (hd.atPoint |z|) ((hd.atPoint z).congr'
    (Eventually.of_forall fun _ => (cost_abs _ _).symm))

theorem even (z : ℝ) : f (-z) = f z := by rw [← hd.radial (-z),abs_neg,hd.radial]

theorem convex : ConvexOn ℝ univ f := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb he
  simp only [smul_eq_mul]
  apply le_of_tendsto_of_tendsto (hd.atPoint _)
    (((hd.atPoint x).const_mul a).add ((hd.atPoint y).const_mul b))
  exact Eventually.of_forall fun j => (cost_convex _).2 (mem_univ _) (mem_univ _) ha hb he

theorem lower (hk : Tendsto κ atTop atTop) :
    ∃ c η : ℝ, 0 < c ∧ 0 < η ∧ ∀ y z : ℝ, 0 < y → y ≤ z →
      c*(z/y)^(1+η)*f y ≤ f z := by
  obtain ⟨c,η,hc,hη,h⟩ := superlinear_loss
  refine ⟨c,η,hc,hη,fun y z hy hyz => ?_⟩
  apply le_of_tendsto_of_tendsto ((hd.value hk y).const_mul _) (hd.value hk z)
  have hn : Tendsto (fun j => (κ j:ℝ≥0)) atTop atTop := tendsto_natCast_atTop_atTop.comp hk
  filter_upwards [hn.eventually (estimates.window.angle_small z zero_lt_one),
    hn.eventually_gt_atTop 0] with j he ht
  have hw := angularWidth_pos ht
  have hl := h _ _ (mul_pos hw hy) (mul_le_mul_of_nonneg_left hyz hw.le)
    (show angularWidth (κ j)*z ≤ 1 by rw [mul_comm]; exact he)
  rw [mul_div_mul_left _ _ hw.ne'] at hl
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (beta_pos _).le
  exact (mul_left_comm _ _ _).le.trans (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))

theorem upper (hk : Tendsto κ atTop atTop) :
    ∃ m : ℕ, 0 < m ∧ ∀ y z : ℝ, 0 < y → y ≤ z → f z ≤ (2*(z/y))^m * f y := by
  obtain ⟨m,hm,h⟩ := estimates.window.upper_power
  refine ⟨m,hm,fun y z hy hyz => ?_⟩
  apply le_of_tendsto_of_tendsto (hd.value hk z) ((hd.value hk y).const_mul _)
  have hn : Tendsto (fun j => (κ j:ℝ≥0)) atTop atTop := tendsto_natCast_atTop_atTop.comp hk
  filter_upwards [hn.eventually (estimates.window.angle_small (2*z) zero_lt_one),
    hn.eventually_gt_atTop 0] with j he ht
  have hw := angularWidth_pos ht
  have hy' := hy.trans_le hyz
  have hl := h (mul_pos hw hy) ((one_le_div hy).mpr hyz)
    (show 2*(z/y)*(angularWidth (κ j)*y) ≤ 1 from le_trans
      (le_of_eq (show _ = 2*z*angularWidth (κ j) by field_simp)) he)
    (show |angularWidth (κ j)*z| ≤ z/y*(angularWidth (κ j)*y) from le_of_eq
      (by rw [abs_of_pos (mul_pos hw hy')];field_simp))
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (beta_pos _).le
  exact (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)).trans_eq (mul_left_comm _ _ _)

theorem positive (hk : Tendsto κ atTop atTop) (hz : z ≠ 0) : 0 < f z := by
  have ha := abs_pos.mpr hz
  rw [← hd.radial]
  rcases le_total |z| 1 with h|h
  · obtain ⟨m,_,hu⟩ := hd.upper hk
    have he := hu _ _ ha h
    rw [hd.unit hk] at he
    exact pos_of_mul_pos_right (zero_lt_one.trans_le he) (by positivity)
  obtain ⟨c,η,hc,_,hl⟩ := hd.lower hk
  apply lt_of_lt_of_le _ (hl _ _ zero_lt_one h)
  rw [hd.unit hk]
  positivity

theorem units (hl : Converges ρ κ A₀ W₀ σ ν) (τ : Time) :
    τ.val * f (W₀ τ / τ.val) = A₀ τ := by
  have hτ : 0 < τ.val := τ.property
  have h := (show Tendsto (fun j => cost (κ j)) atTop (𝓝 f) from hd).eval
    ((hl.width_ratio τ).div_const τ.val)
  apply tendsto_nhds_unique (h.const_mul τ.val)
  apply (hl.height_ratio τ).congr'
  have ht := hl.stretch_large τ
  have h₁ := angular_contraction.loss_pos zero_lt_one le_rfl
  filter_upwards [hl.positive,ht.eventually (beta_div_tendsto.eventually_lt_const h₁),
    ht.eventually (estimates.window.angle_small 1 (half_pos zero_lt_one))] with j hn he hv
  have hw := angularWidth_pos (Nat.cast_pos.mpr hn)
  have hs := stretch_pos hn τ
  have hp : 0 < (κ j:ℝ) := Nat.cast_pos.mpr hn
  have h₀ : angularWidth (κ j)*(spatialWidth (stretch (κ j) τ)/spatialWidth (κ j)/τ.val) =
      angularWidth (stretch (κ j) τ) := by
    simp only [spatialWidth,stretch_val,NNReal.coe_natCast]
    field_simp
  have hu : |angularWidth (stretch (κ j) τ)| ≤ 1/2 := by
    rw [abs_of_pos (angularWidth_pos hs)]
    exact (one_mul _).symm.le.trans hv
  simp only [cost,ContinuousMap.coe_mk,h₀,inside hu]
  rw [← angularWidth_loss hs he.le,stretch_val]
  ring

end CostLimit

end
end KPZ.Profiles
