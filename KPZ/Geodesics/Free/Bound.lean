module

public import KPZ.Geodesics.Free.Growth

@[expose] public section

namespace KPZ.Geodesics

open MeasureTheory Filter Set Topology
open KPZDirectedLandscape
open scoped NNReal ENNReal
noncomputable section

namespace Free

open Real Intrinsic Intervals Calibration Fields
open Comparison Comparison.Endpoint Comparison.Shape Comparison.Motion

variable {W A : ℕ → ℝ} {k l : ℕ → ℕ} {ν : FieldLaw} {F : Passage}
  {D B C p G M R L r x y z s t u a b c d : ℝ} {N T J : ℝ≥0}
  {i j m o : ℤ} {n : ℕ} {ρ : Timeline}
  {K : ℕ} {w α : ℝ}
  {ι : Type*} {l₀ : Filter ι} {X : ι → Model K B R C p r L}
  {η E : ℝ}

def ratio (K : ℕ) (B : ℝ) := (Geodesics.radius K B+2*K)*B

theorem ratio_pos (K : ℕ) (hB : 1 ≤ B) : 0 < ratio K B := by
  have := zero_lt_one.trans_le (radius_one hB K)
  have := zero_lt_one.trans_le hB
  unfold ratio
  positivity

def level (K : ℕ) (B r : ℝ) := r+log (2+Geodesics.radius K B)+log (2+Geodesics.radius K B)

structure Bounds (Y : Model K B R C p r L) (T : ℝ≥0) : Prop where
  width : spatialWidth T ≤ ratio K B * Y.w
  reverse : Y.w ≤ ratio K B * spatialWidth T
  amplitude : Y.amplitude ≤ ratio K B * beta T
  lower : beta T ≤ ratio K B * Y.amplitude

variable {Y : Model K B R C p r L}

theorem bounds (hK : 1 ≤ K) (hB : 1 ≤ B) (ha : Y.amplitude ≤ B*beta Y.n)
    (hc : Compact gridTimes (horizon K Y.n) (Geodesics.radius K B) a d i i) :
    Bounds Y (duration a d) := by
  have ht := hc.duration_pos
  have hr := radius_one hB K
  have h₀ := zero_lt_one.trans_le hB
  have h₁ := zero_lt_one.trans_le hr
  have hb := beta_pos (duration a d)
  have hw := spatialWidth_pos ht
  have hw' := Y.law.width
  have ha' := Y.law.amplitude
  have hK' : 1 ≤ (K:ℝ) := by exact_mod_cast hK
  have h₂ := NNReal.coe_le_coe.mpr (horizon_ge hK Y.n)
  have hl : ((Y.n:ℝ≥0):ℝ) ≤ Geodesics.radius K B * duration a d :=
    h₂.trans (by rw [Endpoint.span hc.time.le]; exact hc.long)
  have hu : (duration a d:ℝ) ≤ 2*K*((Y.n:ℝ≥0):ℝ) := by
    have h₃ := hc.left
    have h₄ := hc.right
    rw [horizon_cast] at h₃ h₄
    rw [Endpoint.span hc.time.le,NNReal.coe_natCast]
    linarith only [h₃,h₄]
  have hD : 1 ≤ 2*(K:ℝ) := by linarith
  constructor
  · refine (compare_width ht Y.positive' hD hu).trans ?_
    have h₃ := mul_le_mul_of_nonneg_left Y.width (zero_le_one.trans hD)
    unfold ratio
    linarith only [h₃,show 0 ≤ Geodesics.radius K B*B*Y.w by positivity]
  · refine Y.law.upper.trans ?_
    have h₃ := mul_le_mul_of_nonneg_left (compare_width Y.positive' ht hr hl) h₀.le
    unfold ratio
    linarith only [h₃,show 0 ≤ 2*K*B*spatialWidth (duration a d) by positivity]
  · refine ha.trans ?_
    have h₃ := mul_le_mul_of_nonneg_left (Perturb.compare_beta ht Y.positive' hr hl) h₀.le
    unfold ratio
    linarith only [h₃,show 0 ≤ 2*K*B*beta (duration a d) by positivity]
  · refine (Perturb.compare_beta Y.positive' ht hD hu).trans ?_
    have h₃ := mul_le_mul_of_nonneg_left Y.law.lower (zero_le_one.trans hD)
    unfold ratio
    linarith only [h₃,show 0 ≤ Geodesics.radius K B*B*Y.amplitude by positivity]

theorem estimate (hK : 1 ≤ K)
    (hc : Compact gridTimes (horizon K Y.n) (Geodesics.radius K B) a d i i)
    (hm : Master (1/2) (1/2) G M gridTimes (horizon K Y.n) r Y.clocks)
    (ht : 1 ≤ duration a d) (o : ℤ) :
    Estimate (1/2) (1/2) (duration a d) (G*level K B r)
      (G*(level K B r)^M*beta (duration a d)) i o (Y.clocks (a,d)) := by
  have h₀ := hc.duration_pos
  have h₁ := NNReal.coe_pos.mpr h₀
  have h₂ := spatialWidth_pos (Y.positive'.trans_le (horizon_ge hK _))
  have h₃ := (div_le_iff₀ h₁).mpr (by rw [Endpoint.span hc.time.le]; exact hc.long :
    (horizon K Y.n:ℝ) ≤ Geodesics.radius K B * duration a d)
  have h₄ := (div_le_iff₀ h₂).mpr hc.leftSite
  have h₅ : Shape.weight (horizon K Y.n) (spanScale a d) i r ≤ level K B r := by
    rw [spanScale,max_eq_right ht,Shape.weight,level]
    exact add_le_add (add_le_add_right
      (Real.log_le_log (by positivity) (add_le_add_right h₃ _)) _)
      (Real.log_le_log (by positivity) (add_le_add_right h₄ _))
  have h₆ := hm hc.start hc.finish hc.left hc.time hc.right i o _ (Or.inl h₅)
  rwa [spanScale,max_eq_right ht] at h₆

theorem slow (hh : Hypotheses) (h : Approaches l₀ X F) (hB : 1 ≤ B)
    (ha : ∀ j, (X j).amplitude ≤ B*beta (X j).n)
    (hi : Interior K s t x x) (y : ℝ) :
    ∀ᶠ j in l₀, |(((X j).site y:ℝ)-(X j).site x)/duration ((X j).time s) ((X j).time t)| ≤
      1/2 := by
  have ht := NNReal.tendsto_coe_atTop.mp (h.duration hi.forward)
  have hu := ((h.site hB y).sub (h.site hB x)).abs
  filter_upwards [h.compact hB hi,ht.eventually (hh.window.angle_small
    ((|y-x|+1)*ratio K B) (by norm_num : (0:ℝ) < 1/2)),
    hu.eventually (gt_mem_nhds (by linarith : |y-x| < |y-x|+1))] with j hc hv hd
  have hw := (X j).law.width
  rw [Model.position,Model.position,← sub_div,abs_div,abs_of_pos hw,div_lt_iff₀ hw] at hd
  apply le_trans _ hv
  apply (speed_iff hc.duration_pos).mp
  rw [mul_assoc]
  exact hd.le.trans (mul_le_mul_of_nonneg_left (bounds hi.size hB (ha j) hc).reverse (by positivity))

end Free

end
end KPZ.Geodesics
