module

public import KPZ.Geodesics.Grid

@[expose] public section

namespace KPZ.Geodesics

open MeasureTheory Filter Set Topology
open KPZDirectedLandscape
open scoped NNReal ENNReal
noncomputable section

open Real Intrinsic Intervals Calibration Fields
open Comparison Comparison.Endpoint Comparison.Shape Comparison.Motion

variable {W A : ℕ → ℝ} {k l : ℕ → ℕ} {ν : FieldLaw} {F : Passage}
  {D B C p G M R L r x y z s t u a b c d : ℝ} {N T J : ℝ≥0}
  {i j m o : ℤ} {n : ℕ} {ρ : Timeline}
  {K : ℕ} {w α : ℝ}
  {ι : Type*} {l₀ : Filter ι} {X : ι → Model K B R C p r L}

structure Interior (K : ℕ) (s t x y : ℝ) : Prop where
  size : 1 ≤ K
  left : -(K:ℝ) < s
  right : t < K
  gap : 1/(K:ℝ) < t-s
  first : |x| < K
  last : |y| < K

theorem Interior.forward (h : Interior K s t x y) : s < t :=
  sub_pos.mp (lt_of_le_of_lt (by positivity : 0 ≤ 1/(K:ℝ)) h.gap)

theorem interiors (hst : s < t) (x y : ℝ) : ∀ᶠ K : ℕ in atTop, Interior K s t x y := by
  have hl := tendsto_natCast_atTop_atTop (R := ℝ)
  have h₁ := (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop hl).eventually
    (gt_mem_nhds (sub_pos.mpr hst))
  filter_upwards [eventually_ge_atTop 1,hl.eventually_gt_atTop (-s),hl.eventually_gt_atTop t,
    h₁,hl.eventually_gt_atTop |x|,hl.eventually_gt_atTop |y|] with i hi hs ht hh hx hy
  exact ⟨hi,by linarith,ht,hh,hx,hy⟩

theorem horizon_ge (hK : 1 ≤ K) (n : ℕ) : n ≤ horizon K n :=
  le_mul_of_one_le_left bot_le (by exact_mod_cast hK)

theorem Model.near (Y : Model K B R C p r L) (hK : 1 ≤ K) (hB : 1 ≤ B)
    (hi : |Y.position i| ≤ K) : Near (horizon K Y.n) (radius K B) i := by
  have h₀ := Y.law.width
  rw [position,abs_div,abs_of_pos h₀,div_le_iff₀ h₀] at hi
  have h₁ := spatialWidth_mono Y.positive' (horizon_ge hK _)
  have h₂ : (K:ℝ)*B ≤ radius K B := le_add_of_nonneg_left (by positivity)
  have h₃ := zero_lt_one.trans_le hB
  unfold Motion.Near
  apply hi.trans
  apply (mul_le_mul_of_nonneg_left Y.law.upper (Nat.cast_nonneg K)).trans
  rw [← mul_assoc]
  exact mul_le_mul h₂ h₁ (spatialWidth_pos Y.positive').le (zero_le_one.trans (radius_one hB _))

theorem Model.compact (Y : Model K B R C p r L) (hB : 1 ≤ B)
    (h : Interior K (Y.stamp s) (Y.stamp t) (Y.position i) (Y.position o)) :
    Compact gridTimes (horizon K Y.n) (radius K B) (Y.time s) (Y.time t) i o := by
  have hn := Y.positive
  have hK : 1 ≤ (K:ℝ) := by exact_mod_cast h.size
  have hk := zero_lt_one.trans_le hK
  have hs : -(K:ℝ)*Y.n ≤ (Y.time s:ℝ) := (le_div_iff₀ hn).mp h.left.le
  have ht : (Y.time t:ℝ) ≤ K*(Y.n:ℝ) := (div_le_iff₀ hn).mp h.right.le
  have hu : (Y.time s:ℝ) < Y.time t := Int.cast_lt.mpr (Y.stamp_strict h.forward)
  have hl := (div_lt_iff₀ hk).mp h.gap
  have h₁ : (Y.n:ℝ) ≤ K*((Y.time t:ℝ)-Y.time s) := by
    rw [Y.time_diff]
    linarith only [mul_lt_mul_of_pos_right hl hn]
  have h₂ : (K:ℝ)*K ≤ radius K B := by
    have := zero_lt_one.trans_le hB
    unfold radius
    linarith only [mul_nonneg (Nat.cast_nonneg K) (zero_le_one.trans hB)]
  refine ⟨⟨mem_grid _,mem_grid _,by rw [horizon_cast]; linarith,hu,
    by rw [horizon_cast]; exact ht⟩,?_,Y.near h.size hB h.first.le,Y.near h.size hB h.last.le⟩
  rw [horizon_cast]
  linarith only [mul_le_mul_of_nonneg_left h₁ hk.le,mul_le_mul_of_nonneg_right h₂
    (sub_nonneg.mpr hu.le)]

theorem Approaches.compact (h : Approaches l₀ X F) (hB : 1 ≤ B) (hi : Interior K s t x y) :
    ∀ᶠ i in l₀, Compact gridTimes (horizon K (X i).n) (radius K B)
      ((X i).time s) ((X i).time t) ((X i).site x) ((X i).site y) := by
  filter_upwards [(h.stamp s).eventually (lt_mem_nhds hi.left),
    (h.stamp t).eventually (gt_mem_nhds hi.right),
    ((h.stamp t).sub (h.stamp s)).eventually (lt_mem_nhds hi.gap),
    (h.site hB x).abs.eventually (gt_mem_nhds hi.first),
    (h.site hB y).abs.eventually (gt_mem_nhds hi.last)] with i hs ht hv hx hy
  exact (X i).compact hB ⟨hi.size,hs,ht,hv,hx,hy⟩

theorem Approaches.feasible (h : Approaches l₀ X F) (hB : 1 ≤ B) (hi : Interior K s t x y) :
    ∀ᶠ i in l₀, reaches false ((X i).clocks ((X i).time s,(X i).time t))
      ((X i).site x) ((X i).site y) := by
  filter_upwards [h.compact hB hi,(h.duration hi.forward).eventually_ge_atTop L] with i hc ht
  exact (X i).regular.feasible hc ht

end
end KPZ.Geodesics
