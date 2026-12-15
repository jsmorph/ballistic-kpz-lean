module

public import KPZ.ShortRows.Tests
public import KPZ.Gain.Theorem

@[expose] public section

namespace KPZ.ShortRows

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals Comparison.Endpoint Comparison.Shape Comparison.Motion
open Response Response.Coordinates Response.Coordinates.Band Response.Coordinates.Annulus

variable {p B C E m R D Y : ℝ} {s r t : ℝ≥0} {i j : ℤ}
variable {u v a b : ℝ} {S : Set ℝ} {y : Input} {Z : Zone}

def Loops (D L H : ℝ) (s : ℝ≥0) :=
  ∀ R : ℕ, D*spatialWidth s ≤ R → ∀ (z : ℤ) (u : ℝ),
    ∃ a : Addition (rectangle u (u+(s:ℝ)/2) (window z R))
      (crossing u (u+(s:ℝ)/2) (window z R) z 0 (speed*((s:ℝ)/2) + H*beta (4*(s/2)))),
      (law.prod noiseLaw).map a.act ≤ ENNReal.ofReal (exp (L*H^2)) • law

theorem loops : ∃ D L : ℝ, 0 < D ∧ 0 < L ∧ ∀ H : ℝ, 1 ≤ H →
    ∀ᶠ s : ℝ≥0 in atTop, Loops D L H s := by
  obtain ⟨D,L,hD,hL,h⟩ := loop_change (Force.loop_probability_two beta_upper_growth)
  refine ⟨D,L,hD,hL,fun H hH => ?_⟩
  have ht : Tendsto (fun s : ℝ≥0 => s/2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  filter_upwards [ht.eventually (h H hH),eventually_gt_atTop 0] with s hs hs' R hR z u
  have hw := spatialWidth_mono (show 0 < s/2 by positivity)
    (show s/2 ≤ s from div_le_self hs'.le (by norm_num))
  simpa only [NNReal.coe_div,NNReal.coe_ofNat,rpow_two]
    using hs R ((mul_le_mul_of_nonneg_left hw hD.le).trans hR) z u

namespace Layout.Catalogue

variable {A : Layout} (P : A.Catalogue)

structure Change (S : Set ℝ) (a : P.Entry) (K : ℝ) where
  event : Set Input
  measurable : MeasurableSet event
  add : Addition (P.region a) event
  density : (law.prod noiseLaw).map add.act ≤ ENNReal.ofReal K • law
  force : ∀ {z}, Regular z → z ∈ event → P.Forced S a z

variable {P} {L H : ℝ}

theorem change (hl : Loops D L H A.s) (hc : A.Cuts S)
    (hr : D*spatialWidth A.s ≤ P.radius) (a : P.Entry) (hH : 1 ≤ H)
    (hg : A.bottom a.2.2 + 2*A.L ≤ H*beta A.s) :
    Nonempty (P.Change S a (exp (L*H^2))) := by
  let c := a.2.1.val
  let k := a.1.val
  have he : A.front k + (A.s:ℝ)/2 = A.back k := by unfold Layout.front Layout.back; ring
  have h := hl P.radius hr c (A.front k)
  rw [he] at h
  obtain ⟨e,hd⟩ := h
  refine ⟨_,crossing_measurable,e,hd,?_⟩
  intro z hz hevent
  have hx : c ∈ window c 0 := by simp
  obtain ⟨w,hw,hs,hh⟩ := hevent _ hx _ hx
  have hu : c ∈ window c P.radius := by simp
  have hy := hz.consistent (A.front k) (A.back k)
  have hi := Force.confined (window c P.radius)
    (show Path (KPZ.restrict _ (read z (A.front k) (A.back k) (window c P.radius))) c w by
      rwa [hy _ _ (Finset.Subset.refl _)]) (hs.symm ▸ hu)
  refine ⟨⟨A.front k,c⟩,⟨A.back k,c⟩,le_rfl,le_rfl,hu,hu,w,
    ⟨hc.front k a.1.isLt,hc.back k a.1.isLt,A.middle k,hi.segment hy hw,hs⟩,
    inside.of_visits (fun _ h => P.fits c a.2.1.property (h.mem hi)),?_⟩
  have hb : A.s ≤ 4*(A.s/2) := by
    rw [← NNReal.coe_le_coe]
    push_cast
    linarith [A.s_pos]
  change _ ≤ earned (A.front k) (A.back k) w
  unfold earned
  linarith only [hg,hh,congrArg (speed * ·) he,
    mul_le_mul_of_nonneg_left (beta_mono A.duration hb) (zero_le_one.trans hH)]

end Layout.Catalogue

end
end KPZ.ShortRows
