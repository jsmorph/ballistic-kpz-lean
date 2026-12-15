module

public import KPZ.Response.Unfavorable.Line
public import KPZ.Strip

@[expose] public section

namespace KPZ.Response

open MeasureTheory Filter Set Topology Real Calibration Fields Unfavorable
open scoped NNReal
noncomputable section

variable {ω η : Slice} {t : ℝ≥0} {A H D b : ℝ}

def favorable (A H D b : ℝ) (t : ℝ≥0) : Set Slice :=
  {ω | ∀ x ∈ band b A, ∀ y ∈ band b A,
    ∃ w, Path (ω (band b D)) x w ∧ endpoint x w = y ∧
      speed*t - score w ≤ -H}

def unfavorable (A H b : ℝ) (t : ℝ≥0) : Set Slice :=
  suppressed (band b A) (speed*t - H)

theorem favorable_iff (hc : Consistent ω) (hD : A ≤ D) :
    ω ∈ favorable A H D b t ↔
      ∀ x : ℤ, |(x:ℝ)-b| ≤ A → ∀ y : ℤ, |(y:ℝ)-b| ≤ A →
        ∃ w, Segment ω x w ∧ inside (band b D) x w ∧ endpoint x w = y ∧
          speed*t - score w ≤ -H := by
  constructor
  · intro h x hx y hy
    obtain ⟨w,hw,he,hs⟩ := h x (mem_band.mpr hx) y (mem_band.mpr hy)
    let B := band b D
    have hi : inside B x w := Force.confined B
      (s := ω B) (by rw [hc B B le_rfl]; exact hw) (by
        rw [he]
        exact mem_band.mpr (hy.trans hD))
    exact ⟨w,hi.segment hc hw,hi,he,hs⟩
  intro h x hx y hy
  obtain ⟨w,hw,hi,he,hs⟩ := h x (mem_band.mp hx) y (mem_band.mp hy)
  exact ⟨w,hw.at_box hc hi,he,hs⟩

theorem unfavorable_iff (hc : Consistent ω) :
    ω ∈ unfavorable A H b t ↔
      ∀ x : ℤ, |(x:ℝ)-b| ≤ A → ∀ w, Segment ω x w →
        H < speed*t - score w := by
  simp only [unfavorable,suppressed_iff hc,mem_band]
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => lt_sub_comm

theorem favorable_up (h : (ω (band b D)).Sublist
    (η (band b D))) (hp : ω ∈ favorable A H D b t) :
    η ∈ favorable A H D b t := by
  intro x hx y hy
  obtain ⟨w,hw,he,hs⟩ := hp x hx y hy
  obtain ⟨v,hv,hv',hle,_⟩ := hw.insert h
  exact ⟨v,hv,hv'.trans he,(sub_le_sub_left (Nat.cast_le.mpr hle) _).trans hs⟩

theorem favorable_local (h : ω (band b D) = η (band b D)) :
    ω ∈ favorable A H D b t ↔ η ∈ favorable A H D b t := by
  simp only [favorable,Set.mem_ofPred_eq,h]

theorem unfavorable_down (h : ∀ B, (ω B).Sublist (η B)) (hp : η ∈ unfavorable A H b t) :
    ω ∈ unfavorable A H b t := suppressed_down h hp

theorem favorable_mono {A' H' D' : ℝ} (hc : Consistent ω)
    (ha : A' ≤ A) (hh : H' ≤ H) (hd : D ≤ D') (hp : ω ∈ favorable A H D b t) :
    ω ∈ favorable A' H' D' b t := by
  have hi : band b A' ⊆ band b A := band_subset (by simpa)
  have ho : band b D ⊆ band b D' := band_subset (by simpa)
  intro x hx y hy
  obtain ⟨w,hw,he,hs⟩ := hp x (hi hx) y (hi hy)
  obtain ⟨v,hv,hv',hle,_⟩ := hw.insert (hc.sublist ho)
  exact ⟨v,hv,hv'.trans he,
    (sub_le_sub_left (Nat.cast_le.mpr hle) _).trans (hs.trans (neg_le_neg hh))⟩

theorem unfavorable_mono {A' H' : ℝ} (ha : A' ≤ A) (hh : H' ≤ H) :
    unfavorable A H b t ⊆ unfavorable A' H' b t := by
  have hi : band b A' ⊆ band b A := band_subset (by simpa)
  exact fun _ h B x hx w hw hv =>
    (h B x (hi hx) w hw hv).trans_le (sub_le_sub_left hh _)

theorem measurable_favorable (A H D b : ℝ) (t : ℝ≥0) :
    MeasurableSet (favorable A H D b t) := by
  let U := {p : History | ∀ x ∈ band b A, ∀ y ∈ band b A,
    ∃ w, Path p x w ∧ endpoint x w = y ∧ speed*t - score w ≤ -H}
  exact (MeasurableSet.of_discrete (s := U)).preimage
    (measurable_pi_apply (band b D))

theorem measurable_unfavorable (A H b : ℝ) (t : ℝ≥0) :
    MeasurableSet (unfavorable A H b t) := measurable_suppressed _ _

end
end KPZ.Response
