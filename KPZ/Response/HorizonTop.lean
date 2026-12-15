module

public import KPZ.Response.HorizonStage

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

variable {g : Descent} {d : ComparisonData} {S : Set ℝ} {y : Input} {D l j : ℕ}
    {c : Center} {N : ℝ≥0} {a b : ℝ} {x i : ℤ} {w p : List Move}

def Limited (A : Constants d g) (S : Set ℝ) (y : Input) (l : ℕ)
    (c : Center) (N : ℝ≥0) (x : ℤ) (w : List Move) (j : ℕ) :=
  ∀ ⦃a b⦄, Stage g S c N l j a b →
    ∀ ⦃i p⦄, Part y (-c.2) a b (N-c.2) x w i p →
      |(endpoint i p:ℝ)-i| ≤ 2^(j+A.J)*spatialWidth (g.stage l j)

theorem Descent.pad (g : Descent) (l j : ℕ) (ht : (N:ℝ) < 2*(g.stage l (j+1):ℝ)) :
    (N:ℝ)+2 ≤ g.stage l (j+3) := by
  have h₁ := g.stage_succ l (j+1)
  have h₂ := g.stage_succ l (j+2)
  have h₃ := mul_le_mul_of_nonneg_right g.big (g.stage_pos l (j+1)).le
  have h₄ := mul_le_mul_of_nonneg_right g.big (g.stage_pos l (j+2)).le
  linarith only [h₁,h₂,h₃,h₄,ht,g.stage_ge l (j+1)]

theorem Horizon.top (h : Horizon d S y D l c N) (hw : Candidate S y l c N x w)
    (A : Constants d g) (hd : Covers g D N)
    (ht : 2*(g.stage l j:ℝ) ≤ N) (hu : (N:ℝ) < 2*(g.stage l (j+1):ℝ)) :
    Limited A S y l c N x w j := by
  let k := g.index l (j+3)
  let M := A.F*(1+1+(1+4*speed)+(d.level k l)^d.p)
  have hh : g.index l j ≤ k := g.index_mono l (Nat.le_add_right j 3)
  have hk : k < D := by
    apply hd
    change (g.stage l (j+3):ℝ) ≤ _
    rw [g.stage_three]
    exact mul_le_mul_of_nonneg_left (by linarith only [ht,N.coe_nonneg]) (by positivity)
  have ht' : (N:ℝ)+2 ≤ dyad k := g.pad l j hu
  have h₁ := h.initial_range hw hk (g.index_ge l (j+3)) ht' A.control
  have h₂ : spatialWidth (dyad k) ≤ (g.K:ℝ)^3*spatialWidth (g.stage l j) :=
    (dyad_factor hh (g.stage_three l j)).2
  have h₃ := A.start l j
  change 2*(g.K:ℝ)^3*M ≤ _ at h₃
  have hf := zero_lt_one.trans_le A.large
  have hs := speed_pos
  have he := zero_lt_one.trans_le (d.level_ge k l)
  have hm : 0 ≤ 2*M := by unfold M; positivity
  intro a b ha i p hp
  have h₄ : Boxed (dyad k) M i p := part_boxed hp h₁
  refine (sites_difference h₄.start h₄.finish).trans ?_
  linarith only [mul_le_mul_of_nonneg_left h₂ hm,
    mul_le_mul_of_nonneg_right h₃ (spatialWidth_pos (dyad_pos (g.index l j))).le]

namespace Constants

def size (A : Constants d g) (l j : ℕ) :=
  boxSize d A.F A.L (g.index l j) l (j+A.J)

theorem size_pos (A : Constants d g) (l j : ℕ) : 0 < A.size l j :=
  boxSize_pos d A.large A.scale _ _ _

def budget (A : Constants d g) (l j : ℕ) := d.uniform (g.index l j) l (A.size l j)

theorem budget_pos (A : Constants d g) (l j : ℕ) : 0 < A.budget l j :=
  d.uniform_pos _ _ (A.size_pos l j).le

def Gentle (A : Constants d g) (l : ℕ) := ∀ j : ℕ,
    64*g.A*angularWidth (g.stage l (j+1)) ≤ angularWidth (g.stage l j) ∧
    g.A*2^(j+A.J)*angularWidth (g.stage l j) ≤ 1/2

end Constants

end Shell

end Coordinates

end Response

end
end KPZ
