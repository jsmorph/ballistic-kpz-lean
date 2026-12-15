module

public import KPZ.Horizon.Upper

@[expose] public section

namespace KPZ.Horizon

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open Profiles KPZDirectedLandscape Intrinsic Drift Set

variable {f g d : Line} {a b r x y : ℝ}

def pair (a b : ℝ) (p : Line × Line) :=
  (p.1 + linearDrift a,Profiles.recenter 0 (upper a b p.1 p.2))

def advance (τ : Time) (a b : ℝ) (w : (Line × Line) × Passage) :=
  (Profiles.update τ ((pair a b w.1).1,w.2),Profiles.update τ ((pair a b w.1).2,w.2))

@[fun_prop] theorem measurable_pair (a b : ℝ) : Measurable (pair a b) :=
  (measurable_fst.add_const _).prodMk ((continuous_recenter_left _).measurable.comp
    (measurable_upper a b measurable_fst measurable_snd))

@[fun_prop] theorem measurable_advance (τ : Time) (a b : ℝ) : Measurable (advance τ a b) := by
  unfold advance
  fun_prop

theorem pair_second (a b : ℝ) (p : Line × Line) (x : ℝ) :
    (pair a b p).2 x = upper a b p.1 p.2 x - upper a b p.1 p.2 0 := by
  simp [pair,Profiles.recenter]

theorem pair_sublinear (hab : a < b) (hf : Sublinear f) (hg : Sublinear g) :
    Sublinear ((pair a b (f,g)).2 - linearDrift b) := by
  intro ε hε
  obtain ⟨C,hC,h⟩ := upper_sublinear hab hf hg ε hε
  refine ⟨C + |upper a b f g 0|,by positivity,fun x => ?_⟩
  simp only [ContinuousMap.sub_apply,pair_second,linearDrift_apply]
  rw [sub_right_comm]
  apply (abs_sub _ _).trans
  change |upper a b f g x - b*x| + |upper a b f g 0| ≤ _
  exact (add_le_add_left (h x) _).trans_eq (by ring)

end
end KPZ.Horizon
