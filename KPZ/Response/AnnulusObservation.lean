module

public import KPZ.Response.AnnulusTiming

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

variable {g : Ratio} {r : ℕ → ℝ≥0} {x i j k z : ℤ} {m l R : ℕ} {A L a b c : ℝ}
    {N : ℝ≥0} {S U : Set ℝ} {y : Input} {w : List Move} {J P : Prizes}

theorem Global.track (h : Global U N R A y) (hg : Scales g r m A L)
    (hc : Timing S U N r m i a) (hy : Sampled S y)
    (hz : J.site z ∈ window 0 R) (hw : (objective J N).Near y L z w)
    (hj : Stop y a (J.site z) w j) (hx : |(j:ℝ)-x| ≤ 1) :
    Tracked g S r i x m y (J.site z) w := by
  have hr := hg.toSchedule
  choose! X hX using fun k (hk : k ≤ 3*m+1) =>
    hy.stop hc.initial (hc.cut k hk) hc.finish (hc.start hr hk) (hc.end_le k) hw.1.2.1
  have h₁ (k : ℕ) (hk : k ≤ 3*m) :=
    h.boundary hg hc hk hz hw (hX (k+1) (by omega)) (hX k (by omega)) hj hx
  refine ⟨X,⟨hc.cut,?_,?_,h₁ 0 (by omega),h₁ (3*m) le_rfl⟩,hX⟩
  · intro k hk
    have hv := hy.valid hc.initial hc.finish N.coe_nonneg J
    exact hy.arc hc.initial (hc.cut _ (by omega)) (hc.cut _ (by omega))
      (hc.cut _ (by omega)) hc.finish (hc.start hr (by omega))
      (hr.lt i (k+1)).le (hr.lt i k).le (hc.end_le k) hv hw (hg.slack_le k)
      (hX (k+2) (by omega)) (hX (k+1) (by omega)) (hX k (by omega))
  intro k hk
  have hd := (NNReal.coe_le_coe.mpr (hr.mono (Nat.zero_le k))).trans (hr.before i k)
  exact h.velocity hg hz hw (hc.extra (hc.cut _ (by omega))) (hc.extra (hc.cut _ (by omega)))
    (hc.start hr (by omega)) (hc.end_le k)
    (hd.trans (sub_le_sub_left (hr.lt i (k+1)).le _))
    (hX (k+2) (by omega)) (hX k (by omega))

/-- Disjoint prefixes within one site of a prescribed position, with
continuations retaining the stated slack in both problems. -/
def Observed (J P : Prizes) (N : ℝ≥0) (R : ℕ) (a : ℝ) (x : ℤ) (L : ℝ) (y : Input) :=
  ∃ i j w f u v, J.site i ∈ window 0 R ∧ P.site j ∈ window 0 R ∧
    (objective J N).Near y L i (w++f) ∧ (objective P N).Near y L j (u++v) ∧
    Segment (read y 0 a) (J.site i) w ∧ Segment (read y 0 a) (P.site j) u ∧
    |(endpoint (J.site i) w:ℝ)-x| ≤ 1 ∧ |(endpoint (P.site j) u:ℝ)-x| ≤ 1 ∧
    Coarse.Apart (read y 0 a) (J.site i) w (P.site j) u

variable {C p H M Y Q : ℝ} {T : Fin m → Set Input} {d : Fin m}

theorem Observed.detect (h : Observed J P N R a x L y)
    (hg : Scales g r m A L) (hc : Timing S U N r m i a)
    (hy : Sampled S y) (hu : Coarse.Sound U y) (hm : Global U N R A y)
    (hH : 1 ≤ H) (hh : g.Hop C p H) (hp : 1 ≤ p) (hY : 1 ≤ Y)
    (hQ : 4 ≤ Q) (hd : g.Detects C p H Y M Q (r (target d)))
    (hf : (frame Q (r (target d)) i x).Ready S N)
    (hG : y ∈ g.good S r i x C p Y T d) :
    y ∈ Coarse.Event (frame Q (r (target d)) i x) S (Q*beta (r (target d)))
      (objective J N) (objective P N) ∩ T d := by
  obtain ⟨z,o,w,f,u,v,hz,ho,hw,ht,h₁,h₂,h₃,h₄,hn⟩ := h
  have h₅ := hm.track hg hc hy hz hw ⟨w,f,rfl,h₁,rfl⟩ h₃
  have h₆ := hm.track hg hc hy ho ht ⟨u,v,rfl,h₂,rfl⟩ h₄
  have hj := target_hi d
  have hv := hy.valid hc.initial hc.finish N.coe_nonneg
  exact event hg.toSchedule hg.shrink hy hH hh hp hY hQ hd hf
    (hc.start hg.toSchedule (by omega)) hc.low hc.horizon hG (hg.slack_le _) (hv J) (hv P)
    hw ht hu hc.extra hc.observe h₁ h₂ hn h₅ h₆

end Annulus

end Coordinates

end Response

end
end KPZ
