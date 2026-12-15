module

public import KPZ.Response.ShellConfinement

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

structure Wide (S : Set ℝ) (r : ℝ≥0) (a b : ℝ) : Prop where
  left : a ∈ S
  right : b ∈ S
  low : -8*(r:ℝ) ≤ a
  time : a ≤ b
  high : b ≤ 8*(r:ℝ)

variable {d : ComparisonData} {S : Set ℝ} {y : Input} {D l : ℕ} {r : ℝ≥0}
    {a b c f B C u : ℝ} {i : ℤ} {w : List Move}

theorem wide (h : Geometry.Span S r a b) : Wide S r a b :=
  ⟨h.left,h.right,by linarith only [h.low,r.coe_nonneg],h.order,
    by linarith only [h.high,r.coe_nonneg]⟩

theorem Wide.sub (h : Wide S r a b) (hc : c ∈ S) (hf : f ∈ S)
    (ha : a ≤ c) (ht : c ≤ f) (hb : f ≤ b) : Wide S r c f :=
  ⟨hc,hf,h.low.trans ha,ht,hb.trans h.high⟩

theorem Wide.span (h : Wide S r a b) : b-a ≤ 16*(r:ℝ) :=
  by linarith only [h.high,h.low]

theorem dyad_eight (l : ℕ) : (dyad (l+3):ℝ) = 8*(dyad l:ℝ) := by
  rw [dyad_real,dyad_real,pow_add]
  ring

theorem Wide.window (h : Wide S (dyad l) a b) : InWindow S (l+3) a b :=
  ⟨h.left,h.right,by rw [dyad_eight]; linarith only [h.low],h.time,by rw [dyad_eight]; exact h.high⟩

theorem expand_site (hB : 0 ≤ B) (hi : NearZero (dyad l) B i) :
    NearZero (dyad (l+3)) B i :=
  hi.trans (mul_le_mul_of_nonneg_left
    (spatialWidth_mono (dyad_pos _) (dyad_mono (Nat.le_add_right _ _))) hB)

theorem expand_box (hB : 0 ≤ B) (hw : Boxed (dyad l) B i w) :
    Boxed (dyad (l+3)) B i w := fun _ h => expand_site hB (hw h)

theorem shrink_box (hB : 0 ≤ B) (hw : Boxed (dyad (l+3)) B i w) :
    Boxed (dyad l) (8*B) i w := by
  have ht := dyad_mono (Nat.le_add_right l 3)
  have h := (spatialWidth_ratio (dyad_pos _) ht).1
  rw [div_le_div_iff₀ (NNReal.coe_pos.mpr (dyad_pos _)) (spatialWidth_pos (dyad_pos _)),
    dyad_eight] at h
  have h' : spatialWidth (dyad (l+3)) ≤ 8*spatialWidth (dyad l) :=
    le_of_mul_le_mul_left (by linarith only [h]) (NNReal.coe_pos.mpr (dyad_pos l))
  intro j hj
  exact (hw hj).trans ((mul_le_mul_of_nonneg_left h' hB).trans_eq (by ring))

theorem beta_eight (l : ℕ) : beta (dyad (l+3)) ≤ 8*beta (dyad l) := by
  have h := beta_ratio (dyad_pos _) (dyad_mono (Nat.le_add_right l 3))
  rw [div_le_div_iff₀ (NNReal.coe_pos.mpr (dyad_pos _)) (beta_pos _),dyad_eight] at h
  exact le_of_mul_le_mul_left (by linarith only [h]) (NNReal.coe_pos.mpr (dyad_pos l))

theorem ComparisonData.level_eight (d : ComparisonData) (l : ℕ) : d.level (l+3) l = d.level 3 0 := by
  simp [level,severity]

def factor := 1 + 2*incline (1/2)

theorem factor_ge : 1 ≤ factor := by unfold factor; linarith only [cone_half.incline_nonneg]

def ComparisonData.budget (d : ComparisonData) (B : ℝ) :=
  8*factor*d.constant*(size d.Z 3 0 B)^d.p

theorem ComparisonData.budget_pos (d : ComparisonData) (hB : 0 ≤ B) :
    0 < d.budget B := by
  have hc := d.constant_pos
  have hs := zero_lt_one.trans_le (size_ge d.confidence hB 3 0)
  have hf := zero_lt_one.trans_le factor_ge
  unfold budget
  positivity

theorem ComparisonData.error_local (d : ComparisonData) (l : ℕ) (hB : 0 ≤ B) (hu : 0 < u) :
    factor*d.error (l+3) l B (u*dyad l) ≤ d.budget B*u^d.γ*beta (dyad l) := by
  have hr := NNReal.coe_pos.mpr (dyad_pos l)
  have hh : u*dyad l / (dyad (l+3):ℝ) ≤ u := by
    rw [div_le_iff₀ (NNReal.coe_pos.mpr (dyad_pos _)),dyad_eight]
    linarith only [mul_pos hu hr]
  have hc := d.constant_pos
  have hs := zero_lt_one.trans_le (size_ge d.confidence hB 3 0)
  have hf := zero_lt_one.trans_le factor_ge
  rw [error,show size d.Z (l+3) l B = size d.Z 3 0 B by
    exact congrArg (· + log (2+B)) (d.level_eight l),budget]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (by positivity) hh d.decay.le) (by positivity))
      (beta_eight l) (beta_pos _).le (by positivity)) hf.le).trans_eq ?_
  ring

end Shell

end Coordinates

end Response

end
end KPZ
