module

public import KPZ.Response.HorizonParts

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

open Coarse

def surcharge := factor + 2*speed

theorem surcharge_pos : 0 < surcharge := add_pos (zero_lt_one.trans_le factor_ge)
  (mul_pos two_pos speed_pos)

variable {d : ComparisonData} {S : Set ℝ} {y : Input} {D l k : ℕ}
    {a b M : ℝ} {i j : ℤ} {w : List Move}

theorem ordinary_wait (h : Sampled S y) (ha : a ∈ S) (hb : b ∈ S) (ht : a ≤ b) (i : ℤ) :
    ∃ w, Segment (read y a b) i w ∧ endpoint i w = i ∧ -earned a b w ≤ speed*(b-a) := by
  obtain ⟨w,hw,he,_⟩ := h.best ha hb ht (wait_reaches h ha hb i)
  refine ⟨w,hw,he,?_⟩
  unfold earned
  linarith only [Nat.cast_nonneg (α := ℝ) (score w)]

theorem Tested.route (h : Tested d S y D l) (hk : k < D)
    (ha : InWindow S k a b) (ht : a < b) (hM : 0 ≤ M)
    (hi : NearZero (dyad k) M i) (hj : NearZero (dyad k) M j)
    (hv : |(j:ℝ)-i| ≤ (b-a)/4) (hw : Segment (read y a b) i w) (he : endpoint i w = j) :
    ∃ v, Segment (read y a b) i v ∧ endpoint i v = j ∧
      -earned a b v ≤ (1+d.ε)*bill (1/2) (b-a) ((j:ℝ)-i) +
        surcharge*d.uniform k l M*beta (dyad k) := by
  have hu := d.uniform_pos k l hM
  have hb := beta_pos (dyad k)
  rcases le_total (d.uniform k l M * beta (dyad k)) ((b-a)/2) with hl|hl
  · have h₀ := h.estimate hk hM (one_le_mul_of_one_le_of_one_le
      (by norm_num : (1:ℝ) ≤ 2) (by exact_mod_cast dyad_ge k)) ha.left ha.right ha.low ht
        ha.high ha.span
    rw [d.error_full] at h₀
    obtain ⟨v,hv,hj',hc⟩ := h₀.connect d.pos.le d.small hi hj hv hl
    refine ⟨v,hv,hj',hc.trans (add_le_add le_rfl ?_)⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by
      exact mul_nonneg zero_le_two speed_pos.le)) (mul_pos hu hb).le
  refine ⟨w,hw,he,?_⟩
  have h₀ := mul_nonneg (add_nonneg zero_le_one d.pos.le)
    (cone_half.bill_nonneg (sub_pos.mpr ht).le ((j:ℝ)-i))
  have h₁ := mul_pos (zero_lt_one.trans_le factor_ge) (mul_pos hu hb)
  unfold surcharge earned
  linarith only [h₀,h₁,mul_le_mul_of_nonneg_left hl speed_pos.le,
    Nat.cast_nonneg (α := ℝ) (score w)]

theorem Tested.cost (h : Tested d S y D l) (hk : k < D)
    (ha : InWindow S k a b) (ht : a < b) (hM : 0 ≤ M)
    (hw : Segment (read y a b) i w) (hm : Boxed (dyad k) M i w)
    (hv : |(endpoint i w:ℝ)-i| ≤ (b-a)/4) (hc : Competes y a b i w (beta (dyad l)))
    (hl : l ≤ k) :
    -earned a b w ≤ (1+d.ε)*bill (1/2) (b-a) ((endpoint i w:ℝ)-i) +
      (1+surcharge*d.uniform k l M)*beta (dyad k) := by
  obtain ⟨v,hv,he,hu⟩ := h.route hk ha ht hM hm.start hm.finish hv hw rfl
  linarith only [hc hv he,hu,beta_mono (dyad_pos _) (dyad_mono hl)]

theorem Tested.price (h : Tested d S y D l) (hk : k < D)
    (ha : InWindow S k a b) (ht : 1 ≤ b-a) (hM : 0 ≤ M)
    (hw : Segment (read y a b) i w) (hm : Boxed (dyad k) M i w) :
    (1-d.ε)*bill (1/2) (b-a) ((endpoint i w:ℝ)-i) + earned a b w ≤
      d.uniform k l M * beta (dyad k) := by
  refine (h.lower hk ha hw hM hm ht le_rfl).trans ?_
  rw [← d.error_full]
  have hs := zero_lt_one.trans_le (size_ge d.confidence hM k l)
  have hc := d.constant_pos
  have h₀ := zero_lt_one.trans_le ht
  unfold ComparisonData.error
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right ha.span
      (dyad k).coe_nonneg) d.decay.le) (by positivity)) (beta_pos _).le

end Shell

end Coordinates

end Response

end
end KPZ
