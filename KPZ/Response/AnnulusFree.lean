module

public import KPZ.Response.AnnulusDetection
public import KPZ.Comparison.Motion.Theorem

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

open Band

/-- The unrestricted terminal problem, with time centering on every path. -/
def objective (J : Prizes) (N : ℝ) : Coarse.Problem N where
  starts := J.indices
  site := J.site
  launch := J.reward
  stops := Set.univ
  prize := fun _ => 0
  maximum := fun y => J.free (read y 0 N) - speed*N
  measurable := (J.measurable_free.comp (show Measurable (fun y => read y 0 N) by fun_prop)).sub
    measurable_const

variable {S : Set ℝ} {y : Input} {J : Prizes} {a b N L : ℝ} {i j k x : ℤ} {w : List Move}

theorem Sampled.valid (h : Sampled S y) (h₀ : 0 ∈ S) (hN : N ∈ S) (hn : 0 ≤ N)
    (J : Prizes) : (objective J N).Valid y := by
  constructor
  · rintro i w ⟨hi,hw,_⟩
    have h₁ := (h.cost h₀ hN hn hw rfl).2
    have h₂ := score0_le_seed (h.depth _ h₀ _ hN (J.site i)) (endpoint (J.site i) w)
    have h₃ := J.le_free hi (read y 0 N)
    simp only [Coarse.Problem.total,objective,Q0,span hn,sub_zero,flatLevel,earned] at h₁ h₃ ⊢
    linarith only [h₁,h₂,h₃]
  obtain ⟨i,hi,he⟩ := J.free_attained (read y 0 N)
  obtain ⟨j,hj⟩ := freeEnd_exists (h.depth _ h₀ _ hN (J.site i))
  obtain ⟨w,hw,_,hs⟩ := Segment.attained (h.reg.consistent _ _) (h.depth _ h₀ _ hN _) hj
  refine ⟨i,w,⟨hi,hw,Set.mem_univ _⟩,?_⟩
  simp only [Coarse.Problem.total,objective,he,flatLevel,earned,hs]
  ring

theorem near_free (h : (objective J N).Near y L i w) :
    (seed (J.site i) (read y 0 N):ℝ) ≤ score w + L := by
  have h₁ := J.le_free h.1.1 (read y 0 N)
  have h₂ := h.2
  simp only [Coarse.Problem.total,objective,flatLevel,earned] at h₁ h₂
  linarith only [h₁,h₂]

def around (x : ℤ) (y : Input) := spaceMap (Equiv.addRight x) (timeline y)

theorem around_law (x : ℤ) : MeasurePreserving (around x) law process :=
  (spaceMap_law (Equiv.addRight x)).comp timeline_law

theorem passage_around (x : ℤ) (i j : ℤ) (a b : ℝ) (y : Input) :
    passage a b (i-x) (j-x) (around x y) = Q0 (duration a b) i j (read y a b) := by
  simp only [passage,around,spaceMap,timeline,Q0_shift,sub_add_cancel]

theorem reaches_around (x : ℤ) (h : passageScore i j (read y a b) ≠ ⊥) :
    reaches false (around x y (a,b)) (i-x) (j-x) := by
  simpa [reaches,around,spaceMap,timeline,scoreAt,score_shift] using h

theorem Sampled.route (h : Sampled S y) (x : ℤ) (ha : a ∈ S) (hb : b ∈ S)
    (hab : a ≤ b) (hw : Segment (read y a b) i w) (he : endpoint i w = j) :
    Route a b (i-x) (j-x) (around x y) := by
  have hh := (h.cost ha hb hab hw he).1
  refine ⟨hab,reaches_around x hh,?_⟩
  rintro rfl
  obtain ⟨k,hk⟩ := WithBot.ne_bot_iff_exists.mp hh
  have hh' : read y a a = Intervals.empty := funext (h.mesh.empty ha)
  rw [hh'] at hk
  obtain ⟨rfl,rfl⟩ := Marks.empty_score hk.symm
  exact ⟨rfl,by rw [passage_around,hh',Q0,score0_eq hk.symm,span le_rfl]; simp⟩

end Annulus

end Coordinates

end Response

end
end KPZ
