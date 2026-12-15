module

public import KPZ.Response.AnnulusGap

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

namespace Ratio

variable (g : Ratio) {C p : ℝ}

def Hop (C p H : ℝ) :=
  ∀ {S : Set ℝ} {t : ℝ} {r : ℝ≥0} {x : ℤ} {Y : ℝ} {y : Input},
    1 ≤ r → 1 ≤ Y →
    64*g.A*spatialWidth (g.K*(g.K*r)) ≤ g.K*spatialWidth (g.K*r) →
    (g.zone S r t x).Control g.ε C p Y y →
    ∀ {a b d : ℝ} {i j k : ℤ}, (g.zone S r t x).Span a b → (g.zone S r t x).Span b d →
      (r:ℝ) ≤ b-a → (r:ℝ) ≤ d-b → d-b ≤ g.K*(r:ℝ) → d-a = (g.K+1)*(d-b) →
      Arc r a b d i j k y → g.A*|((k:ℝ)-i)/(d-a)| ≤ 1/2 →
      distanceAt (g.K*r) j k ≤
        (distanceAt (g.K*r) j k + distanceAt (g.K*(g.K*r)) i j)/64 +
        (distanceAt r x k + distanceAt (g.K*r) x j)/1024 + H*Y^p

theorem hop (hC : 1 ≤ C) (hp : 1 ≤ p) : ∃ H, 1 ≤ H ∧ g.Hop C p H := by
  obtain ⟨L,hL,hl⟩ := Band.cone_half.distance Range.estimates.window
  have hC' := zero_lt_one.trans_le hC
  have hp' := zero_lt_one.trans_le hp
  have hL' := zero_lt_one.trans_le hL
  obtain ⟨H,hH,hh⟩ := g.absorb (by positivity : 0 < L*(1+4*(3*C*g.K+1))) hp'
  refine ⟨H,hH,?_⟩
  intro S t r x Y y hr hY hs h a b d i j k hab hbd h₁ h₂ h₃ hd haw hm
  have hr' := zero_lt_one.trans_le hr
  have hk := hr'.trans_le (g.le r)
  have hn := hr'.trans_le (g.total r)
  have hb := add_nonneg (distanceAt_nonneg hr' x k) (distanceAt_nonneg hk x j)
  have hv := add_nonneg (distanceAt_nonneg hk j k) (distanceAt_nonneg hn i j)
  rcases le_total |((k:ℝ)-j)/(d-b)| (g.A*|((k:ℝ)-i)/(d-a)|) with hz|hz
  · have hg := g.slow hk hs (sub_pos.mpr hbd.time) hd hz
    rw [show (k:ℝ)-i-(k-j) = j-i by ring] at hg
    exact ((by unfold distanceAt; linarith only [hg] :
        distanceAt (g.K*r) j k ≤
          (distanceAt (g.K*r) j k + distanceAt (g.K*(g.K*r)) i j)/64).trans
        (le_add_of_nonneg_right (div_nonneg hb (by norm_num)))).trans
      (le_add_of_nonneg_right (by positivity))
  let B := distanceAt r x k + distanceAt (g.K*r) x j
  have hj : distanceAt (g.K*(g.K*r)) x j ≤ B :=
    (distanceAt_mono hk (g.le _) x j).trans
      (le_add_of_nonneg_left (distanceAt_nonneg hr' x k))
  have hk' : distanceAt (g.K*(g.K*r)) x k ≤ B :=
    (distanceAt_mono hr' (g.total _) x k).trans
      (le_add_of_nonneg_right (distanceAt_nonneg hk x j))
  have had : (g.zone S r t x).Span a d :=
    ⟨hab.left,hbd.right,hab.start,hab.time.trans hbd.time,hbd.stop⟩
  have h₄ := g.bill_bound haw hab.time hbd.time hd hm hz
    (g.estimate hr hY hC'.le h hab h₁ (.inr hj))
    (g.estimate hr hY hC'.le h hbd h₂ (.inr hk'))
    (g.estimate hr hY hC'.le h had (by linarith only [h₁,hbd.time]) (.inr hk'))
  have h₅ := g.distance_bound hr hp' hC' (g.price_ge hY hb) hL hl
    (sub_pos.mpr hbd.time) h₃ h₄
  exact h₅.trans ((hh _ _ hY hb).trans
    (add_le_add (le_add_of_nonneg_left (div_nonneg hv (by norm_num))) le_rfl))

def value (r : ℝ≥0) (x j k : ℤ) :=
  distanceAt r x k + 32*distanceAt (g.K*r) j k

theorem value_nonneg {r : ℝ≥0} (hr : 0 < r) (x j k : ℤ) : 0 ≤ g.value r x j k :=
  add_nonneg (distanceAt_nonneg hr x k) (mul_nonneg (by norm_num)
    (distanceAt_nonneg (hr.trans_le (g.le _)) j k))

theorem previous {r : ℝ≥0} (hr : 1 ≤ r) (x k l : ℤ) :
    32*distanceAt (g.K*r) x k ≤ g.value r x k l := by
  have hr' := zero_lt_one.trans_le hr
  have hw := spatialWidth_pos hr'
  have hw' := spatialWidth_pos (hr'.trans_le (g.le r))
  have h₁ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (abs_sub_le (k:ℝ) l x) hw'.le) (by norm_num : (0:ℝ) ≤ 32)
  rw [abs_sub_comm (k:ℝ) l,add_div] at h₁
  have h₂ : 32*(|(l:ℝ)-x| / spatialWidth (g.K*r)) ≤ |(l:ℝ)-x| / spatialWidth r := by
    rw [← mul_div_assoc,div_le_div_iff₀ hw' hw]
    linarith only [mul_le_mul_of_nonneg_left (g.expand r hr) (abs_nonneg ((l:ℝ)-x))]
  unfold value distanceAt
  linarith only [h₁,h₂]

/-- The two-neighbor inequality (enc-double). -/
theorem contract {r : ℝ≥0} {i j k l x : ℤ} {U : ℝ}
    (hr : 1 ≤ r) (hu : 0 ≤ U)
    (hh : distanceAt (g.K*(g.K*r)) j k ≤
      (distanceAt (g.K*(g.K*r)) j k + distanceAt (g.K*(g.K*(g.K*r))) i j)/64 +
      (distanceAt (g.K*r) x k + distanceAt (g.K*(g.K*r)) x j)/1024 + U) :
    g.value (g.K*r) x j k ≤ (g.value r x k l + g.value (g.K*(g.K*r)) x i j)/8 + 64*U := by
  have hr' := zero_lt_one.trans_le hr
  have ht := hr'.trans_le (g.total r)
  have hp := g.previous hr x k l
  have hn := g.value_nonneg hr' x k l
  unfold value at *
  linarith only [hh,hp,hn,hu,distanceAt_nonneg ht x j,
    distanceAt_nonneg (ht.trans_le (g.le _)) i j]

end Ratio

end Annulus

end Coordinates

end Response

end
end KPZ
