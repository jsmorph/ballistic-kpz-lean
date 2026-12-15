module

public import KPZ.Intrinsic.Compact

@[expose] public section

namespace KPZ.Intrinsic

open MeasureTheory Filter Set Topology Interpolation Intervals Fields Calibration
open KPZDirectedLandscape KPZDirectedLandscape.FieldProbability
open scoped ENNReal NNReal
noncomputable section

variable {W A : ℕ → ℝ} {p α C : ℝ} {K : Set R4up} {n : ℕ}

open Comparison.Endpoint

variable {w a B D L δ : ℝ} {i j : Vertex} {s t : ℝ≥0}

structure Step (i j : Vertex) (h : ℝ≥0) : Prop where
  first : |(i.2.1:ℝ)-j.2.1| ≤ h
  last : |(i.2.2.2:ℝ)-j.2.2.2| ≤ h
  start : |(i.1:ℝ)-j.1| ≤ spatialWidth h
  finish : |(i.2.2.1:ℝ)-j.2.2.1| ≤ spatialWidth h

theorem coord {u v : ℤ} (ha : 0 < a) (h : dist ((u:ℝ)/a) ((v:ℝ)/a) ≤ δ) :
    |(u:ℝ)-v| ≤ δ*a := by
  rwa [Real.dist_eq,← sub_div,abs_div,abs_of_pos ha,div_le_iff₀ ha] at h

theorem Step.one (h : Step i j s) (hne : i ≠ j) : 1 ≤ s := by
  by_contra! hs
  have ht : (s:ℝ) < 1 := by exact_mod_cast hs
  have hw := spatialWidth_le s
  have e {u v : ℤ} (hu : |(u:ℝ)-v| ≤ s) : u = v := by
    by_contra h
    exact (hu.trans_lt ht).not_ge (by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr h))
  exact hne (Prod.ext (e (h.start.trans hw))
    (Prod.ext (e h.first) (Prod.ext (e (h.finish.trans hw)) (e h.last))))

theorem Units.resolve (hu : Units n w a B) (hB : 1 ≤ B) (hne : i ≠ j)
    (hd : dist (embed w n i) (embed w n j) ≤ δ) (h : B*δ ≤ 1) :
    ∃ s : ℝ≥0, 1 ≤ s ∧ s ≤ n ∧ (s:ℝ) = B*δ*n ∧ Step i j s := by
  have hδ := dist_nonneg.trans hd
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr hu.time
  have hp : (0:ℝ≥0) < n := Nat.cast_pos.mpr hu.time
  have hb := zero_lt_one.trans_le hB
  let s : ℝ≥0 := ⟨B*δ*n,by positivity⟩
  have hs : (s:ℝ) = B*δ*n := rfl
  have hm : δ*n ≤ (s:ℝ) := mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left hδ hB) hn.le
  have hw : δ*w ≤ spatialWidth s := by
    calc
      _ ≤ δ*(B*spatialWidth n) := mul_le_mul_of_nonneg_left hu.upper hδ
      _ = B*δ*spatialWidth n := by ring
      _ ≤ _ := by
        rcases hδ.eq_or_lt with rfl|hl
        · simp [spatialWidth,hs]
        exact width_lower_ratio (NNReal.coe_pos.mp (by rw [hs]; positivity)) hp h
          (by rw [hs,NNReal.coe_natCast])
  simp only [embed,Prod.dist_eq,max_le_iff] at hd
  have hh : Step i j s :=
    ⟨(coord hn hd.2.1).trans hm,(coord hn hd.2.2.2).trans hm,
      (coord hu.width hd.1).trans hw,(coord hu.width hd.2.2.1).trans hw⟩
  refine ⟨s,hh.one hne,?_,hs,hh⟩
  rw [← NNReal.coe_le_coe,NNReal.coe_natCast,hs]
  exact mul_le_of_le_one_left hn.le h

/-- The pressure comparison, oriented toward short intervals and with exponent at most one. -/
theorem short_growth :
    ∃ α R : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 < R ∧ ∀ s t : ℝ≥0, 1 ≤ s → s ≤ t →
      beta s ≤ R*((s:ℝ)/t)^α*beta t := by
  obtain ⟨c,η,hc,hη,h⟩ := beta_growth
  refine ⟨min 1 η,c⁻¹,by positivity,min_le_left _ _,by positivity,?_⟩
  intro s t hs hst
  have hs' := NNReal.coe_pos.mpr (zero_lt_one.trans_le hs)
  have ht' := NNReal.coe_pos.mpr ((zero_lt_one.trans_le hs).trans_le hst)
  have hb := zero_lt_one.trans_le (beta_one_le s)
  have hi := h s t hs hst
  have he : ((s:ℝ)/t)^η ≤ ((s:ℝ)/t)^(min 1 η) :=
    Real.rpow_le_rpow_of_exponent_ge (by positivity)
      ((div_le_one ht').mpr (NNReal.coe_le_coe.mpr hst)) (min_le_right _ _)
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (by positivity)) (zero_le_one.trans (beta_one_le _)))
  rw [← inv_div,Real.inv_rpow (by positivity),← mul_inv,inv_mul_eq_div]
  rw [le_div_iff₀ (by positivity)]
  linarith only [(le_div_iff₀ hb).mp hi]

end
end KPZ.Intrinsic
