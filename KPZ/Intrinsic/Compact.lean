module

public import KPZ.Intrinsic.Moments
public import KPZ.Comparison.Endpoint.Theorem
public import KPZ.Fields.Scales

@[expose] public section

namespace KPZ.Intrinsic

open MeasureTheory Filter Set Topology Interpolation Intervals Fields Calibration
open KPZDirectedLandscape KPZDirectedLandscape.FieldProbability
open scoped ENNReal NNReal
noncomputable section

variable {W A : ℕ → ℝ} {p α C : ℝ} {K : Set R4up} {n : ℕ}

open Comparison.Endpoint

variable {w a B D L δ : ℝ} {i j : Vertex} {s t : ℝ≥0}

structure Units (n : ℕ) (w a B : ℝ) : Prop where
  time : 0 < n
  width : 0 < w
  amplitude : 0 < a
  upper : w ≤ B*spatialWidth n
  lower : beta n ≤ B*a

def Scaled (W A : ℕ → ℝ) :=
  ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ n in atTop, Units n (W n) (A n) B

theorem pressure_scales : Scaled (fun n => spatialWidth n) (fun n => beta n) := by
  refine ⟨1,le_rfl,?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact ⟨hn,spatialWidth_pos (by exact_mod_cast hn),zero_lt_one.trans_le (beta_one_le _),
    by simp,by simp⟩

structure InRange (n : ℕ) (D : ℝ) (i : Vertex) : Prop where
  forward : i.2.1 < i.2.2.2
  span : beta (duration i.2.1 i.2.2.2) ≤ D*beta n
  radius : OnScale D i.2.1 i.2.2.2 i.1 i.2.2.1

theorem compact_window (hk : IsCompact K) (hne : K.Nonempty) :
    ∃ L δ : ℝ, 1 ≤ L ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ z ∈ K, ‖z.val‖ ≤ L ∧ 2*δ ≤ z.val.2.2.2-z.val.2.1 := by
  obtain ⟨L,hl⟩ := hk.exists_bound_of_continuousOn
    (show ContinuousOn (fun z : R4up => z.val) K from continuous_subtype_val.continuousOn)
  obtain ⟨y,_,hy⟩ := hk.exists_isMinOn hne
    (show ContinuousOn (fun z : R4up => z.val.2.2.2-z.val.2.1) K from by fun_prop)
  let d := y.val.2.2.2-y.val.2.1
  have hd : 0 < d := sub_pos.mpr y.property
  refine ⟨max 1 L,min (d/2) 1,le_max_left _ _,by positivity,min_le_right _ _,?_⟩
  exact fun z hz => ⟨(hl _ hz).trans (le_max_right _ _),
    (show 2*min (d/2) 1 ≤ d by linarith [min_le_left (d/2) (1:ℝ)]).trans (hy hz)⟩

theorem beta_upper_ratio (hs : 0 < s) (ht : 0 < t) (hD : 1 ≤ D)
    (h : (s:ℝ) ≤ D*t) : beta s ≤ D*beta t := by
  rcases le_total s t with hst|hst
  · exact (beta_mono hs hst).trans (le_mul_of_one_le_left
      (zero_le_one.trans (beta_one_le t)) hD)
  have hb := (div_le_div_iff₀ (NNReal.coe_pos.mpr hs) (zero_lt_one.trans_le
    (beta_one_le s))).mp (beta_ratio ht hst)
  apply le_of_mul_le_mul_left _ (NNReal.coe_pos.mpr ht)
  linarith only [hb,mul_le_mul_of_nonneg_left h (zero_le_one.trans (beta_one_le t))]

theorem width_lower_ratio (hs : 0 < s) (ht : 0 < t) (hδ : δ ≤ 1)
    (h : δ*t ≤ (s:ℝ)) : δ*spatialWidth t ≤ spatialWidth s := by
  rcases le_total s t with hst|hst
  · have hb := (div_le_div_iff₀ (NNReal.coe_pos.mpr ht) (spatialWidth_pos ht)).mp
      (spatialWidth_ratio hs hst).1
    apply le_of_mul_le_mul_left _ (NNReal.coe_pos.mpr ht)
    linarith only [hb,mul_le_mul_of_nonneg_left h (spatialWidth_pos ht).le]
  exact (mul_le_of_le_one_left (spatialWidth_pos ht).le hδ).trans (spatialWidth_mono ht hst)

theorem corner_size {i : ℤ} {x : ℝ} (hw : 0 < w) (h : Corner (w*x) i) (hx : |x| ≤ L) :
    |(i:ℝ)| ≤ 1+w*L := by
  have hb : |w*x| ≤ w*L := by rw [abs_mul,abs_of_pos hw]; gcongr
  exact (abs_sub_abs_le_abs_sub (i:ℝ) (w*x)).trans h.close |>
    fun hi => by linarith

theorem Units.corners (hu : Units n w a B) (hL : 1 ≤ L) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hn : 2 ≤ δ*n) (hw : 1 ≤ spatialWidth n)
    (hD : 2+2*L ≤ D) (hD' : 2+2*B*L ≤ D*δ)
    {z : R4up} (hz : ‖z.val‖ ≤ L) (hg : 2*δ ≤ z.val.2.2.2-z.val.2.1)
    (hi : Corners (scale w n z.val) i) : InRange n D i := by
  simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff] at hz
  obtain ⟨hx,hs,hy,ht⟩ := hi
  have he : (0:ℝ) < n := Nat.cast_pos.mpr hu.time
  have hp : (0:ℝ≥0) < n := Nat.cast_pos.mpr hu.time
  have h₁ : |(i.2.1:ℝ)-n*z.val.2.1| ≤ 1 := hs.close
  have h₂ : |(i.2.2.2:ℝ)-n*z.val.2.2.2| ≤ 1 := ht.close
  have low : δ*n ≤ (i.2.2.2:ℝ)-i.2.1 := by
    linarith only [hn,(abs_le.mp h₁).2,(abs_le.mp h₂).1,
      mul_le_mul_of_nonneg_left hg he.le]
  have lt : (i.2.1:ℝ) < i.2.2.2 := sub_pos.mp ((mul_pos hδ he).trans_le low)
  have high : (i.2.2.2:ℝ)-i.2.1 ≤ D*n := by
    have he' : (1:ℝ) ≤ n := by exact_mod_cast hu.time
    linarith only [he',(abs_le.mp (corner_size he hs hz.2.1)).1,
      (abs_le.mp (corner_size he ht hz.2.2.2)).2,mul_le_mul_of_nonneg_right hD he.le]
  have hd : 1 ≤ D := by linarith
  have hv := width_lower_ratio (span_pos lt) hp hδ' (by rw [span lt.le,NNReal.coe_natCast]; exact low)
  refine ⟨Int.cast_lt.mp lt,beta_upper_ratio (span_pos lt) hp hd ?_,?_⟩
  · rwa [span lt.le,NNReal.coe_natCast]
  unfold OnScale
  apply le_trans _ (mul_le_mul_of_nonneg_left hv (zero_le_one.trans hd))
  have hz' := (abs_sub _ _).trans (add_le_add (corner_size hu.width hy hz.2.2.1)
    (corner_size hu.width hx hz.1))
  apply hz'.trans
  linarith only [hw,mul_le_mul_of_nonneg_right hu.upper (zero_le_one.trans hL),
    mul_le_mul_of_nonneg_right hD' (zero_le_one.trans hw)]

theorem uniform_range (hk : IsCompact K) (hne : K.Nonempty) (B : ℝ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ n in atTop, ∀ {w a : ℝ}, Units n w a B →
      ∀ i, Near K n w i → InRange n D i := by
  obtain ⟨L,δ,hL,hδ,hδ',hw⟩ := compact_window hk hne
  let D := max (2+2*L) ((2+2*B*L)/δ)
  have hD : 2+2*L ≤ D := le_max_left _ _
  have hD' : 2+2*B*L ≤ D*δ := (div_le_iff₀ hδ).mp (le_max_right _ _)
  refine ⟨D,by linarith,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (2/δ),
    ((spatialWidth_tendsto beta_growth).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
    with n hn hn' w a hu i hi
  obtain ⟨z,hz,hi⟩ := hi
  exact hu.corners hL hδ hδ' ((div_le_iff₀' hδ).mp hn) hn' hD hD'
    (hw z hz).1 (hw z hz).2 hi

end
end KPZ.Intrinsic
