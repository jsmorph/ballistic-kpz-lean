module

public import KPZ.Response.NestBounds

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Nest

open Coarse
open scoped ENNReal Classical

open Geometry Calibration

variable {μ : Modulus} {d : Bounds μ} {c : Center} {z : Tile} {N r : ℝ≥0} {T : Set ℝ}
    {x y : Input} {a b : ℝ} {Q K τ : ℝ} {i j : ℤ} {w : List Move}

theorem Nearby.adjacent (h : Nearby d.Q c z N r T)
    (hi : adj (frame d.Q r z).D i) : NearZero (8*r) d.K (i-c.1) := by
  obtain ⟨m,hm,hi⟩ := hi
  have h₀ : 0 ≤ d.Q := by linarith only [d.width]
  have h₁ : |(i:ℝ)-m| ≤ 1 := by exact_mod_cast hi
  have h₂ : |(m:ℝ)-z.2| ≤ d.Q * spatialWidth r + 1 := by
    have h' := Nat.cast_le (α := ℝ) |>.mpr (mem_window.mp hm)
    simp at h'
    exact h'.trans (Nat.ceil_lt_add_one (mul_nonneg h₀ (spatialWidth_pos h.pos).le)).le
  have hw := spatialWidth_mono h.pos (up_mono r)
  rw [NearZero,Int.cast_sub]
  apply (abs_sub_le (i:ℝ) m c.1).trans
  have hK : 0 ≤ d.K := by linarith only [h₀,d.large]
  linarith only [h₁,h₂,abs_sub_le (m:ℝ) z.2 c.1,h.space,h.width,hw,
    mul_le_mul_of_nonneg_right d.large (spatialWidth_pos h.pos).le,
    mul_le_mul_of_nonneg_left hw hK]

theorem Nearby.middle (h : Nearby d.Q c z N r T) (hi : i ∈ (frame d.Q r z).B) :
    NearZero (8*r) (coreRadius μ) (i-c.1) := by
  have h₁ := Band.outer_bound (spatialWidth_pos
    (show 0 < 6*r by have := h.pos; positivity)).le z.2 hi
  have h₂ := spatialWidth_mono (show 0 < 6*r by have := h.pos; positivity)
    (show 6*r ≤ 8*r from mul_le_mul_of_nonneg_right (by norm_num) r.coe_nonneg)
  have hw := spatialWidth_mono h.pos (up_mono r)
  rw [NearZero,Int.cast_sub]
  apply (abs_sub_le _ (z.2:ℝ) _).trans
  unfold coreRadius
  linarith only [h₁,h₂,hw,h.space,h.width,
    mul_le_mul_of_nonneg_right (μ.large le_rfl) (spatialWidth_pos (h.pos.trans_le
      (up_mono r))).le]

theorem Nearby.enclosed (h : Nearby d.Q c z N r T)
    (hw : Boxed (8*r) (μ.C (coreRadius μ)) (i-c.1) w) : inside (frame d.Q r z).D i w := by
  apply inside.of_visits
  rintro m ⟨u,v,rfl,rfl⟩
  have hj : visits (i-c.1) (u++v) (endpoint i u-c.1) :=
    ⟨u,v,rfl,by simp only [sub_eq_add_neg,endpoint_shift]⟩
  have hh := hw hj
  rw [NearZero,Int.cast_sub] at hh
  apply Band.mem_window_of_real
  apply (abs_sub_le _ (c.1:ℝ) _).trans
  rw [abs_sub_comm (c.1:ℝ)]
  apply le_trans _ (Nat.le_ceil _)
  have hc : 0 ≤ μ.C (coreRadius μ) := by
    linarith only [core_ge μ,μ.large (core_ge μ)]
  linarith only [hh,h.space,mul_le_mul_of_nonneg_left (up_eight h.pos).1 hc,
    mul_le_mul_of_nonneg_right d.margin (spatialWidth_pos h.pos).le]

theorem budget₈ (hr : 0 < r) {A H : ℝ} (hA : 0 ≤ A) (hH : 8*A ≤ H) :
    A*beta (8*r) ≤ H*beta r := by
  linarith only [mul_le_mul_of_nonneg_left (up_eight hr).2 hA,
    mul_le_mul_of_nonneg_right hH (beta_pos r).le]

theorem Clear.path (h : Clear μ d.K τ c N r T x) (hz : Nearby d.Q c z N r T)
    (ha : a ∈ T) (hb : b ∈ T) (hl : (frame d.Q r z).low ≤ a)
    (ht : b ≤ (frame d.Q r z).top) (hg : (r:ℝ)/4 ≤ b-a)
    {B : ℝ} (hB : 1 ≤ B) (hK : B ≤ d.K) (hH : 8*μ.C B ≤ d.H)
    (hi : NearZero (8*r) B (i-c.1)) (hj : NearZero (8*r) B (j-c.1)) :
    ∃ w, Segment (read x a b) i w ∧ endpoint i w = j ∧
      -(d.H*beta r) ≤ Band.earned a b w ∧ Boxed (8*r) (μ.C B) (i-c.1) w := by
  have hs := hz.span ha hb hl (by linarith only [hg,r.coe_nonneg]) ht
  obtain ⟨w,hw,he,hd,hr⟩ := h.bound.bounded.join hB hK hs
    (by norm_num; linarith only [hg]) hi hj
  simp only [sub_eq_add_neg,endpoint_shift,add_left_inj] at he
  refine ⟨w,(h.segment ha hb).mpr hw,he,?_,hr⟩
  have h₁ := budget₈ hz.pos (show 0 ≤ μ.C B by linarith only [hB,μ.large hB]) hH
  rw [Band.earned,sub_sub_sub_cancel_right] at hd
  unfold Band.earned
  linarith only [hd,h₁]

end Nest

end Coordinates

end Response

end
end KPZ
