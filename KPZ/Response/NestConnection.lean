module

public import KPZ.Response.NestLinks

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

/-- Witness endpoints at the two exterior time cuts, bounded using
the unrestricted problem in the old clocks. -/
structure EndsNear (d : Bounds μ) (c : Center) (z : Tile) (N r : ℝ≥0)
    (x : Input) (J : Problem N) (e : Ends) : Prop where
  start : e.i ∈ J.starts
  front : Segment (read x 0 (frame d.Q r z).low) (J.site e.i) e.p
  back : Segment (read x (frame d.Q r z).top N) e.z e.q
  finish : endpoint e.z e.q ∈ J.stops
  budget : |J.maximum x - e.base J (frame d.Q r z)| ≤ d.H*beta r
  first : NearZero (8*r) (coreRadius μ) (e.tip J-c.1)
  last : NearZero (8*r) (coreRadius μ) (e.z-c.1)

theorem Bounds.scale (d : Bounds μ) (hr : 0 < r) :
    10*(d.H*beta r) ≤ d.C*beta (6*r) := by
  rw [← mul_assoc]
  exact mul_le_mul d.test (beta_mono hr (le_mul_of_one_le_left r.coe_nonneg (by norm_num)))
    (beta_pos r).le (zero_le_one.trans d.probe)

theorem Nearby.portion (_h : Nearby d.Q c z N r T)
    (ha : left r z ≤ a) (hb : a ≤ right r z) :
    (frame d.Q r z).low ≤ a ∧ a ≤ (frame d.Q r z).top ∧
      (r:ℝ)/4 ≤ a-(frame d.Q r z).low ∧ (r:ℝ)/4 ≤ (frame d.Q r z).top-a := by
  rw [frame_low,frame_top]
  unfold left at ha
  unfold right at hb
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [ha,hb,r.coe_nonneg]

theorem Clear.ceiling (h : Clear μ d.K τ c N r T x) (hz : Nearby d.Q c z N r T)
    (ha : a ∈ T) (hb : b ∈ T) (hu : left r z ≤ a) (hab : a ≤ b) (hv : b ≤ right r z)
    (hi : adj (frame d.Q r z).D i) (hw : Segment (read x a b) i w) :
    Band.earned a b w ≤ d.H*beta r := by
  have hk : 1 ≤ d.K := (core_ge _).trans d.core
  have hs := hz.span ha hb (hz.portion hu (hab.trans hv)).1 hab
    (hz.portion (hu.trans hab) hv).2.1
  have hh := h.bound.bounded.cap hk le_rfl hs ((h.segment ha hb).mp hw)
    (Or.inl (hz.adjacent hi))
  rw [Band.earned,sub_sub_sub_cancel_right] at hh
  exact hh.trans (budget₈ hz.pos (by linarith only [μ.large hk,hk]) d.price)

variable {J : Problem N} {e : Ends}

theorem EndsNear.connect (h : EndsNear d c z N r x J e) (hz : Nearby d.Q c z N r T)
    (hy : Clear μ d.K τ c N r T y) (ha : a ∈ T) (hu : left r z ≤ a)
    (hv : a ≤ right r z) (hi : adj (frame d.Q r z).D i) :
    (∃ p, Segment (read y (frame d.Q r z).low a) (e.tip J) p ∧ endpoint (e.tip J) p = i ∧
      -(d.H*beta r) ≤ Band.earned (frame d.Q r z).low a p) ∧
    (∃ q, Segment (read y a (frame d.Q r z).top) i q ∧ endpoint i q = e.z ∧
      -(d.H*beta r) ≤ Band.earned a (frame d.Q r z).top q) := by
  obtain ⟨hl,ht,h₁,h₂⟩ := hz.portion hu hv
  have hr := hz.pos.trans_le (up_mono r)
  have hk : 1 ≤ d.K := (core_ge _).trans d.core
  have h₃ := hz.adjacent hi
  obtain ⟨p,hp,he,hf,_⟩ := hy.path hz hz.ready.start ha le_rfl ht h₁
    hk le_rfl d.price (h.first.mono hr d.core) h₃
  obtain ⟨q,hq,hg,hb,_⟩ := hy.path hz ha hz.ready.finish hl le_rfl h₂
    hk le_rfl d.price h₃ (h.last.mono hr d.core)
  exact ⟨⟨p,hp,he,hf⟩,⟨q,hq,hg,hb⟩⟩

theorem EndsNear.links (h : EndsNear d c z N r x J e) (hz : Nearby d.Q c z N r T)
    (hy : Clear μ d.K τ c N r T y) :
    Links (frame d.Q r z) T y (d.C*beta (6*r)) (e.tip J) e.z := by
  intro a ha hl ht i hi
  have hu : left r z ≤ a := by
    simp only [frame] at hl
    unfold left
    linarith only [hl,r.coe_nonneg]
  have hv : a ≤ right r z := by
    simp only [frame] at ht
    unfold right
    linarith only [ht,r.coe_nonneg]
  obtain ⟨hl,ht,h₁,h₂⟩ := hz.portion hu hv
  have h₃ := hz.middle hi
  obtain ⟨p,hp,he,hf,hp'⟩ := hy.path hz hz.ready.start ha le_rfl ht h₁
    (core_ge _) d.core d.links h.first h₃
  obtain ⟨q,hq,hg,hb,hq'⟩ := hy.path hz ha hz.ready.finish hl le_rfl h₂
    (core_ge _) d.core d.links h₃ h.last
  have hk : -(d.C*beta (6*r)) ≤ -(d.H*beta r) := neg_le_neg
    ((le_mul_of_one_le_left (mul_nonneg (zero_le_one.trans d.cost) (beta_pos r).le)
      (by norm_num : (1:ℝ) ≤ 10)).trans (d.scale hz.pos))
  exact ⟨⟨p,hp,he,hz.enclosed hp',hk.trans hf⟩,⟨q,hq,hg,hz.enclosed hq',hk.trans hb⟩⟩

end Nest

end Coordinates

end Response

end
end KPZ
