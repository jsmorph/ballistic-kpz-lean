module

public import KPZ.Response.AnnulusMotion

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Annulus

open Calibration Fields Comparison.Endpoint Comparison.Shape Comparison.Motion

structure Scales (g : Ratio) (r : ℕ → ℝ≥0) (m : ℕ) (A L : ℝ) : Prop
    extends Schedule g r where
  shrink : Shrinks g r
  nonneg : 0 ≤ A
  boundary : 1+34*A ≤ 2^m
  width : 1 ≤ spatialWidth (r 0)
  slack : L ≤ beta (r 0)
  speed : g.A*A*angularWidth (r 0) ≤ 1/2

structure Timing (S U : Set ℝ) (N : ℝ≥0) (r : ℕ → ℝ≥0) (m : ℕ) (i : ℤ) (a : ℝ) : Prop where
  initial : 0 ∈ S
  finish : (N:ℝ) ∈ S
  extra : S ⊆ U
  observe : a ∈ U
  late : (r (3*m+1):ℝ) ≤ i
  low : (i:ℝ) ≤ a
  high : a ≤ i+1
  horizon : a ≤ N
  cut : ∀ k ≤ 3*m+1, atCut r i k ∈ S

variable {g : Ratio} {r : ℕ → ℝ≥0} {x i j k : ℤ} {m l R : ℕ} {A L a b c : ℝ}
    {N : ℝ≥0} {S U : Set ℝ} {y : Input} {w : List Move} {J : Prizes}

theorem Timing.start (h : Timing S U N r m i a) (hr : Schedule g r) (hl : l ≤ 3*m+1) :
    0 ≤ atCut r i l :=
  sub_nonneg.mpr ((NNReal.coe_le_coe.mpr (hr.mono hl)).trans h.late)

theorem Timing.end_le (h : Timing S U N r m i a) (l : ℕ) :
    atCut r i l ≤ N := (sub_le_self (i:ℝ) (r l).coe_nonneg).trans (h.low.trans h.horizon)

theorem Scales.slack_le (h : Scales g r m A L) (l : ℕ) :
    L ≤ beta (r l) :=
  h.slack.trans (beta_mono (zero_lt_one.trans_le h.unit) (h.mono (Nat.zero_le l)))

theorem Scales.width_le (h : Scales g r m A L) (l : ℕ) :
    1 ≤ spatialWidth (r l) :=
  h.width.trans (spatialWidth_mono (zero_lt_one.trans_le h.unit) (h.mono (Nat.zero_le l)))

theorem Global.distance (h : Global U N R A y) (hg : Scales g r m A L)
    (hi : J.site i ∈ window 0 R) (hw : (objective J N).Near y L i w)
    (hb : b ∈ U) (hc : c ∈ U) (hs : 0 ≤ b) (ht : c ≤ N) (hd : (r 0:ℝ) ≤ c-b)
    (hj : Stop y b (J.site i) w j) (hk : Stop y c (J.site i) w k) :
    |(k:ℝ)-j| ≤ A*spatialWidth (duration b c) := by
  have hh : r 0 ≤ duration b c := by
    rw [← NNReal.coe_le_coe,span (by linarith only [hd,(r 0).coe_nonneg])]
    exact hd
  exact h hi hw hb hc hs ((show (1:ℝ) ≤ r 0 by exact_mod_cast hg.unit).trans hd) ht
    (hg.slack.trans (beta_mono (zero_lt_one.trans_le hg.unit) hh)) hj hk

theorem Global.velocity (h : Global U N R A y) (hg : Scales g r m A L)
    (hi : J.site i ∈ window 0 R) (hw : (objective J N).Near y L i w)
    (hb : b ∈ U) (hc : c ∈ U) (hs : 0 ≤ b) (ht : c ≤ N) (hd : (r 0:ℝ) ≤ c-b)
    (hj : Stop y b (J.site i) w j) (hk : Stop y c (J.site i) w k) :
    g.A*|((k:ℝ)-j)/(c-b)| ≤ 1/2 := by
  have h₀ := zero_lt_one.trans_le hg.unit
  have hp := (NNReal.coe_pos.mpr h₀).trans_le hd
  have he := span (sub_pos.mp hp).le
  have hh : r 0 ≤ duration b c := by rwa [← NNReal.coe_le_coe,he]
  have h₁ := h.distance hg hi hw hb hc hs ht hd hj hk
  rw [spatialWidth,he] at h₁
  have h₂ : |((k:ℝ)-j)/(c-b)| ≤ A*angularWidth (duration b c) := by
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
    linarith only [h₁]
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left (angularWidth_antitone h₀ hh) hg.nonneg)
  exact (mul_le_mul_of_nonneg_left h₃ (by linarith only [g.step.factor] : 0 ≤ g.A)).trans
    (by rw [← mul_assoc]; exact hg.speed)

variable {z o : ℤ}

theorem Global.boundary (h : Global U N R A y) (hg : Scales g r m A L)
    (hc : Timing S U N r m i a) (hl : l ≤ 3*m)
    (hz : J.site z ∈ window 0 R) (hw : (objective J N).Near y L z w)
    (hj : Stop y (atCut r i (l+1)) (J.site z) w j) (hk : Stop y (atCut r i l) (J.site z) w k)
    (ho : Stop y a (J.site z) w o) (hx : |(o:ℝ)-x| ≤ 1) :
    g.value (r l) x j k ≤ 2^m := by
  have hr := hg.toSchedule
  have ht := zero_lt_one.trans_le (hr.large l)
  have hu := zero_lt_one.trans_le (hr.large (l+1))
  have h₀ := NNReal.coe_le_coe.mpr (hr.mono (Nat.zero_le l))
  have h₁ : (r l:ℝ) ≤ a-atCut r i l := by unfold atCut; linarith only [hc.low]
  have h₂ := hr.before i l
  have h₃ := h.distance hg hz hw (hc.extra (hc.cut _ (by omega))) hc.observe
    (hc.start hr (by omega)) hc.horizon (h₀.trans h₁) hk ho
  have h₄ := h.distance hg hz hw (hc.extra (hc.cut _ (by omega))) (hc.extra (hc.cut _ (by omega)))
    (hc.start hr (by omega)) (hc.end_le l) (h₀.trans h₂) hj hk
  have h₅ := sub_pos.mp ((NNReal.coe_pos.mpr ht).trans_le h₁)
  have h₆ : (duration (atCut r i l) a:ℝ) ≤ 2*r l := by
    rw [span h₅.le]
    unfold atCut
    linarith only [hc.high,show (1:ℝ) ≤ r l by exact_mod_cast hr.large l]
  have h₇ := h₃.trans (mul_le_mul_of_nonneg_left
    (compare_width (span_pos h₅) ht (by norm_num) h₆) hg.nonneg)
  have h₈ : duration (atCut r i (l+1)) (atCut r i l) ≤ r (l+1) := by
    rw [← NNReal.coe_le_coe,span (hr.lt i l).le]
    unfold atCut
    linarith [(r l).coe_nonneg]
  have h₉ := h₄.trans (mul_le_mul_of_nonneg_left
    (spatialWidth_mono (span_pos (hr.lt i l)) h₈) hg.nonneg)
  have hA : distanceAt (r l) x k ≤ 1+2*A := by
    rw [distanceAt,div_le_iff₀ (spatialWidth_pos ht)]
    have h₁₀ := abs_sub_le (k:ℝ) o x
    rw [abs_sub_comm (k:ℝ) o] at h₁₀
    linarith only [h₇,h₁₀,hx,hg.width_le l]
  have hB := (div_le_iff₀ (spatialWidth_pos hu)).mpr h₉
  unfold Ratio.value
  rw [← hr.next l]
  exact (add_le_add hA (mul_le_mul_of_nonneg_left hB (by norm_num))).trans
    (by linarith only [hg.boundary])

end Annulus

end Coordinates

end Response

end
end KPZ
