module

public import KPZ.NestCylinder.Theorem
public import KPZ.NestTests.Union

@[expose] public section

namespace KPZ.Response.Coordinates.Nest

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration

namespace Panels

variable {Q B A ξ h ε : ℝ} {r N s : ℝ≥0} {z : Tile} {u : Option ℝ}

theorem bands (hQ : B+4 ≤ Q) (hB : 1 ≤ B) (hh : 0 < h) (hr : 1 ≤ spatialWidth r)
    (hl : h*spatialWidth r ≤ spatialWidth s) (hu : spatialWidth s ≤ spatialWidth r)
    (z : Tile) :
    Cylinder.InBand (testBand B r z) s z.2 ((B+1)/h) ∧
      Cylinder.margin s (testBand B r z) (frame Q r z).D := by
  have h' : 0 ≤ B*spatialWidth r := mul_nonneg (by linarith) (by linarith)
  have hb (x : ℤ) (hx : x ∈ testBand B r z) :
      |(x:ℝ)-z.2| ≤ B*spatialWidth r + 1 :=
    (Ramp.window_iff.mp hx).trans (Nat.ceil_lt_add_one h').le
  constructor
  · intro x hx
    rw [div_mul_eq_mul_div,le_div_iff₀ hh]
    linarith [mul_le_mul_of_nonneg_right (hb x hx) hh.le,
      mul_le_mul_of_nonneg_left hr hh.le,
      mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ B+1)]
  intro x hx i hi
  apply Band.mem_window_of_real
  apply le_trans _ (Nat.le_ceil _)
  linarith [hb x hx, abs_sub_le (i:ℝ) x z.2, mul_le_mul_of_nonneg_right hQ
    (zero_le_one.trans hr)]

theorem compare (hA : 1 ≤ A) (hu : ∀ w ∈ u, 0 < w) (hh : 0 < h)
    (hb : h*beta r ≤ beta s) (hw : spatialWidth s ≤ spatialWidth r)
    (N : ℝ≥0) (J : Prizes) (z : Tile) (a b : ℝ) :
    event B A ξ r N J z u a b ⊆ SliceFault N J a b (testBand B r z) (A/h*beta s)
      (2*ξ*beta r) ((u.map (·/20)).map (·*spatialWidth s)) := by
  have hl : A*beta r ≤ A/h*beta s := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hh]
    linarith [mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ A)]
  rintro y ⟨i,v,j,w,x,f,z',g,hi,hj,hf,hg,hx,hz,h₁,h₂,ht⟩
  refine ⟨i,v,j,w,x,f,z',g,hi,hj,hf,hg,hx,hz,(neg_le_neg hl).trans h₁,
    (neg_le_neg hl).trans h₂,?_⟩
  cases u with
  | none => exact ht
  | some d =>
    have he : 0 < d := hu d rfl
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ d/20)) ht

theorem panel_bound {ξ₀ : ℝ} {d : ℝ≥0}
    (hQ : B+4 ≤ Q) (hB : 1 ≤ B) (hA : 1 ≤ A)
    (hu : ∀ w ∈ u, 0 < w) (he : 0 < ε) (hξ : 0 < ξ₀) (hd : 0 < d) (hd' : d ≤ 1) :
    ∃ ξ : ℝ, 0 < ξ ∧ ξ ≤ ξ₀ ∧ ∀ᶠ r : ℝ≥0 in atTop,
      ∀ (N : ℝ≥0) (z : Tile), 0 ≤ z.1-6*(r:ℝ) → z.1+6*(r:ℝ) ≤ N →
      ∀ (a b : ℝ), z.1-6*(r:ℝ) ≤ a → b ≤ z.1+6*(r:ℝ) → b-a = d*(r:ℝ) →
      (∃ k : ℤ, a = k) → (∃ k : ℤ, b = k) → ∀ J,
      Rare (box Q r z) (event B A ξ r N J z u a b) (ENNReal.ofReal ε) := by
  have hd₀ := NNReal.coe_pos.mpr hd
  have hD : 0 ≤ (B+1)/(d:ℝ) := div_nonneg (by linarith) hd₀.le
  have hv : ∀ w ∈ u.map (·/20), 0 < w := by
    cases u with
    | none => simp
    | some w =>
      have := hu w rfl
      simp [this]
  obtain ⟨σ,hσ,h⟩ := slice_rare hD (A/(d:ℝ)) _ hv he
  let ξ := min ξ₀ (σ*d/2)
  have hξ' : 0 < ξ := lt_min hξ (by positivity)
  refine ⟨ξ,hξ',min_le_left _ _,?_⟩
  filter_upwards [eventually_gt_atTop 0, (tendsto_id.const_mul_atTop hd).eventually h,
    (spatialWidth_tendsto Fields.beta_growth).eventually_ge_atTop 1] with r hr h hw
  intro N z h₀ hN a b ha hb ht hai hbi J
  obtain ⟨hl,hu',hb',_⟩ := Cylinder.scale hr hd hd'
  obtain ⟨hband,hmargin⟩ := bands hQ hB hd₀ hw hl hu' z
  have hL : 2*ξ*beta r ≤ σ*beta (d*r) := by
    have hm : ξ ≤ σ*d/2 := min_le_right _ _
    linarith [mul_le_mul_of_nonneg_right hm (beta_pos r).le, mul_le_mul_of_nonneg_left hb' hσ.le]
  have he' := h N J a b (h₀.trans ha) (hb.trans hN) (by rwa [NNReal.coe_mul]) hai hbi
    z.2 _ _ hband hmargin _ (by have := beta_pos r; positivity) hL
  refine he'.subset ?_ (slice_measurable _ _ _ _ _ _ _ _) (compare hA hu hd₀ hb' hu' N J z a b)
  intro i hi
  exact ⟨(Int.floor_mono ha).trans hi.1,hi.2.1.trans_le (Int.ceil_mono hb),hi.2.2⟩

end Panels

end
end KPZ.Response.Coordinates.Nest
