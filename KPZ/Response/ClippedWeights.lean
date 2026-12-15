module

public import KPZ.Response.WeightNorm
public import KPZ.Response.MarkSites

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

variable {κ : RightList}

open Marks

namespace Experiment

open Truncation
open scoped ENNReal

def clipX (e : Experiment κ) (n : ℝ≥0) (L : ℝ) (z : ℤ) (p : Slices) :=
  if z ∈ sites n then e.truncatedX L z p else 0

def clipY (e : Experiment κ) (n : ℝ≥0) (z : ℤ) (p : Slices) :=
  if z ∈ sites n then e.Y z p else 0

def discarded (e : Experiment κ) (n : ℝ≥0) (L : ℝ) (z : ℤ) (p : Slices) :=
  (e.X z p - e.clipX n L z p) + (e.Y z p - e.clipY n z p)

variable {e : Experiment κ} {n s t : ℝ≥0} {z : ℤ} {L C D B : ℝ} {p : Slices}

theorem clipX_measurable (e : Experiment κ) (n : ℝ≥0) (L : ℝ) (z : ℤ) :
    Measurable (e.clipX n L z) :=
  Measurable.ite (MeasurableSet.const _) (e.truncatedX_measurable L z) measurable_const

theorem clipY_measurable (e : Experiment κ) (n : ℝ≥0) (z : ℤ) :
    Measurable (e.clipY n z) :=
  Measurable.ite (MeasurableSet.const _) (e.Y_measurable z) measurable_const

theorem discarded_measurable (e : Experiment κ) (n : ℝ≥0) (L : ℝ) (z : ℤ) :
    Measurable (e.discarded n L z) :=
  ((e.X_measurable z).sub (e.clipX_measurable n L z)).add
    ((e.Y_measurable z).sub (e.clipY_measurable n z))

theorem clipX_nonneg (e : Experiment κ) (n : ℝ≥0) (hL : 0 ≤ L) (z : ℤ) (p : Slices) :
    0 ≤ e.clipX n L z p := by
  unfold clipX
  split
  · exact e.truncatedX_nonneg hL _ _
  · exact le_rfl

theorem clipY_nonneg (e : Experiment κ) (n : ℝ≥0) (z : ℤ) (p : Slices) :
    0 ≤ e.clipY n z p := by
  unfold clipY
  split
  · exact e.Y_nonneg _ _
  · exact le_rfl

theorem clipX_le (e : Experiment κ) (n : ℝ≥0) (hL : 0 ≤ L) (hp : Marked p) (z : ℤ) :
    e.clipX n L z p ≤ e.X z p := by
  unfold clipX
  split
  · exact e.truncatedX_le hL hp _
  · exact e.X_nonneg _ _

theorem clipY_le (e : Experiment κ) (n : ℝ≥0) (z : ℤ) (p : Slices) :
    e.clipY n z p ≤ e.Y z p := by
  unfold clipY
  split
  · exact le_rfl
  · exact e.Y_nonneg _ _

theorem discarded_le (e : Experiment κ) (n : ℝ≥0) (hL : 0 ≤ L) (hp : Marked p) (z : ℤ) :
    e.discarded n L z p ≤ weightBound z p :=
  add_le_add ((sub_le_self _ (e.clipX_nonneg n hL z p)).trans (e.X_bound hp z))
    ((sub_le_self _ (e.clipY_nonneg n z p)).trans (e.Y_bound _ _))

theorem discarded_zero (hn : 8 ≤ (n:ℝ)) (he : e.Supported ⌊(n:ℝ)^2⌋₊)
    (hp : Marked p) (hD : 0 ≤ D) (hL : 4+3*D ≤ L) (h : p ∉ exception n z D) :
    e.discarded n L z p = 0 := by
  have h₀ : p.1 ∉ longStart n z := fun h₀ => h (.inl h₀)
  by_cases hz : z ∈ sites n
  · have hs : p.2 ∉ badSlope n D := fun hs => h (.inr ⟨hz,hs⟩)
    simp [discarded,clipX,clipY,hz,good_eq hn he hp hz hD hL h₀ hs]
  · obtain ⟨hx,hy⟩ := absent hn he hz h₀
    simp [discarded,clipX,clipY,hz,hx,hy]

theorem discarded_at_site (hn : 8 ≤ (n:ℝ)) (he : e.Supported ⌊(n:ℝ)^2⌋₊)
    (hD : 0 ≤ D) (hL : 4+3*D ≤ L) (hs : (s:ℝ) ≤ (n:ℝ)^2)
    (hC : 1 ≤ C) (h : (clocks t).real (badSlope n D) ≤ C*(n:ℝ)^10*exp (-scale n))
    (hp : ∀ᵐ p ∂(clocks s).prod (clocks t), Marked p)
    (hW : NormBound ((clocks s).prod (clocks t)) (weightBound z) 2 B) :
    ∫⁻ p, ENNReal.ofReal (e.discarded n L z p) ∂(clocks s).prod (clocks t) ≤
      ENNReal.ofReal (B * (errorScale n C * envelope n z)) := by
  refine restricted_lintegral (exception_measurable n z D)
    (mul_nonneg (errorScale_nonneg _ _) (envelope_pos _ _).le)
    (exception_bound hn hs hC h z) hW (fun _ => by unfold weightBound; positivity) ?_
  exact hp.mono fun p hp => ⟨e.discarded_le n (by linarith) hp z,discarded_zero hn he hp hD hL⟩

theorem discarded_at_cut (hn : 8 ≤ (n:ℝ)) (he : e.Supported ⌊(n:ℝ)^2⌋₊)
    (hD : 0 ≤ D) (hL : 4+3*D ≤ L) (hs : (s:ℝ) ≤ (n:ℝ)^2)
    (hC : 1 ≤ C) (h : (clocks t).real (badSlope n D) ≤ C*(n:ℝ)^10*exp (-scale n))
    (hp : ∀ᵐ p ∂(clocks s).prod (clocks t), Marked p)
    (hW : ∀ z, NormBound ((clocks s).prod (clocks t)) (weightBound z) 2 B) :
    ∫⁻ p, ∑' z, ENNReal.ofReal (e.discarded n L z p) ∂(clocks s).prod (clocks t) ≤
      ENNReal.ofReal (B * errorScale n C * ∑' z, envelope n z) := by
  have hB := (hW 0).nonneg
  rw [lintegral_tsum (f := fun z p => ENNReal.ofReal (e.discarded n L z p))
    (fun z => (e.discarded_measurable _ _ z).ennreal_ofReal.aemeasurable),
    ← (summable_envelope n).tsum_mul_left,ENNReal.ofReal_tsum_of_nonneg
      (fun z => mul_nonneg (mul_nonneg hB (errorScale_nonneg _ _)) (envelope_pos n z).le)
      ((summable_envelope n).mul_left _)]
  refine tsum_le_tsum fun z => ?_
  rw [mul_assoc]
  exact discarded_at_site hn he hD hL hs hC h hp (hW z)

end Experiment

end Response

end
end KPZ
