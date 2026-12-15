module

public import KPZ.Response.HorizonChild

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

variable {g : Descent} {d : ComparisonData} {S : Set ℝ} {y : Input} {D l : ℕ}
    {c : Center} {N : ℝ≥0} {a b : ℝ} {x i : ℤ} {w p : List Move}
    {A : Constants d g}

namespace Constants

theorem center_size (A : Constants d g) (l : ℕ) : A.size l 0 = A.size 0 0 := by
  simp [size,boxSize,ComparisonData.level,severity,Descent.index]

theorem center_budget (A : Constants d g) (l : ℕ) : A.budget l 0 = A.budget 0 0 := by
  rw [budget,budget,A.center_size]
  simp [ComparisonData.uniform,Shell.size,severity,Descent.index]

def price (A : Constants d g) :=
  2*A.L^A.J + (1+surcharge*A.budget 0 0) + 2*A.budget 0 0

theorem price_ge (A : Constants d g) : A.budget 0 0 ≤ A.price := by
  have hs := A.scale
  unfold price
  linarith only [A.budget_pos 0 0,mul_pos surcharge_pos (A.budget_pos 0 0),
    pow_pos hs A.J]

theorem price_pos (A : Constants d g) : 0 < A.price := (A.budget_pos 0 0).trans_le A.price_ge

def radius (A : Constants d g) := 1 + 16*A.size 0 0 + 16*A.price

theorem radius_ge (A : Constants d g) : 1 ≤ A.radius := by
  unfold radius
  linarith only [A.size_pos 0 0,A.price_pos]

theorem central_box (A : Constants d g) (hm : Boxed (g.stage l 0) (A.size l 0) i p) :
    Boxed (dyad l) A.radius i p := by
  have h₁ := (dyad_factor (g.index_ge l 0) (g.stage_zero l)).2
  rw [A.center_size] at hm
  intro z hz
  have h₂ := (hm hz).trans (mul_le_mul_of_nonneg_left h₁ (A.size_pos 0 0).le)
  unfold NearZero radius
  linarith only [h₂,spatialWidth_pos (dyad_pos l),
    mul_pos A.price_pos (spatialWidth_pos (dyad_pos l))]

end Constants

theorem Horizon.central_estimate (h : Horizon d S y D l c N) (hw : Candidate S y l c N x w)
    (he : d.ε = g.ε) (hg : A.Gentle l) (hd : Covers g D N) (hN : 32*(dyad l:ℝ) ≤ N)
    (hp : Part y (-c.2) (-8*dyad l) (8*dyad l) (N-c.2) x w i p) :
    Estimates A l 0 (-8*dyad l) (8*dyad l) i p :=
  h.estimates hw hg (hd.index (by rw [g.stage_zero]; linarith only [hN]))
    (h.limited hw he hg hd hN) (h.central g) hp

theorem Horizon.restricted (h : Horizon d S y D l c N) (hw : Candidate S y l c N x w)
    (he : d.ε = g.ε) (hg : A.Gentle l) (hd : Covers g D N) (hN : 32*(dyad l:ℝ) ≤ N) :
    Restricted y c N (dyad l) A.radius x w := by
  obtain ⟨i,p,hp⟩ := h.part hw (h.central g).toInterior
  exact ⟨i,p,hp,A.central_box (h.central_estimate hw he hg hd hN hp).boxed⟩

theorem Horizon.central_cap (h : Horizon d S y D l c N)
    (hk : g.index l 0 < D) (ha : InWindow S (g.index l 0) a b)
    (hp : Segment (read y a b) i p) (hm : Boxed (g.stage l 0) (A.size l 0) i p) :
    earned a b p ≤ A.budget 0 0 * beta (g.stage l 0) := by
  have h₁ := h.earned_le hk ha hp (A.size_pos _ _).le hm
    (one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 2) (g.stage_ge l 0)) ha.span
  rw [d.error_full] at h₁
  rw [← A.center_budget l]
  exact h₁

end Shell

end Coordinates

end Response

end
end KPZ
