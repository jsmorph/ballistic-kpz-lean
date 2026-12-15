module

public import KPZ.Matching.Scores

@[expose] public section

namespace KPZ.Matching

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Response Response.Coordinates Response.Coordinates.Band
open Response.Coordinates.Geometry

open ShortRows

variable {N : ℝ≥0} {T : Scale} {A B : World N} {P : Seed T A} {Q : Seed T B}
    {s : Row → ℝ} {y z : Input} {a b g l u v : ℝ} {x i j : ℤ} {m n : Bool}

namespace Change

variable (E : Change P Q s y z)
include E

theorem front_max (m : Bool) (hx : NearZero T.r T.w₀ x) :
    A.arrival T m z x ≠ ⊥ ∧ B.arrival T m B.y x ≠ ⊥ ∧
    PathTo T A B m z x (A.frontCost T m z x) ∧ PathTo T B B m B.y x (B.frontCost T m B.y x) := by
  obtain ⟨g,hg,hg'⟩ := E.left m (E.fine.prescribed hx)
  obtain ⟨l,hl,hl'⟩ := Q.original_left m (E.fine.prescribed hx)
  obtain ⟨hu,hu'⟩ := hg.before E.new
  obtain ⟨hv,hv'⟩ := hl.before Q.sampled
  exact ⟨hu,hv,E.path_to hx (World.front_at E.new hu) (hg'.trans hu'),
    Q.path_to E.fine hx (World.front_at Q.sampled hv) (hl'.trans hv')⟩

theorem back_max (hx : NearZero T.r T.w₀ x) :
    PathFrom T A B z x (A.backCost T z x) ∧ PathFrom T B B B.y x (B.backCost T B.y x) := by
  obtain ⟨g,hg,hg'⟩ := E.right (E.fine.prescribed hx)
  obtain ⟨l,hl,hl'⟩ := Q.original_right (E.fine.prescribed hx)
  exact ⟨E.path_from hx (World.back_at E.new x) (hg'.trans (hg.before E.new)),
    Q.path_from E.fine hx (World.back_at Q.sampled x) (hl'.trans (hl.before Q.sampled))⟩

theorem front_le (m : Bool) (hx : NearZero T.r T.w₀ x) (hi : NearZero T.r T.w₀ i) :
    A.frontCost T m z x + B.frontCost T m B.y i ≤
      A.frontCost T m z i + B.frontCost T m B.y x := by
  obtain ⟨_,_,hu,hv,he⟩ := E.cross_left (E.front_max m hx).2.2.1 (E.front_max m hi).2.2.2
  exact he.trans_le (add_le_add (hu.before E.new).2 (hv.before Q.sampled).2)

theorem back_le (hx : NearZero T.r T.w₀ x) (hi : NearZero T.r T.w₀ i) :
    A.backCost T z x + B.backCost T B.y i ≤ A.backCost T z i + B.backCost T B.y x := by
  obtain ⟨_,_,hu,hv,he⟩ := E.cross_right (E.back_max hx).1 (E.back_max hi).2
  exact he.trans_le (add_le_add (hu.before E.new) (hv.before Q.sampled))

theorem front_eq (m : Bool) :
    ∃ d : ℝ, ∀ x, NearZero T.r T.w₀ x → B.arrival T m B.y x = A.arrival T m z x + ↑d := by
  have h₀ : NearZero T.r T.w₀ 0 := by
    unfold NearZero
    rw [Int.cast_zero,abs_zero]
    exact mul_nonneg T.gate_pos.le T.W_pos.le
  refine ⟨B.frontCost T m B.y 0 - A.frontCost T m z 0 +
    (speed*(-T.gate-B.first)+B.level m-B.ref) -
    (speed*(-T.gate-A.first)+A.level m-A.ref),fun x hx => ?_⟩
  obtain ⟨ha,hb,_⟩ := E.front_max m hx
  rw [World.frontCost_eq hb,World.frontCost_eq ha,← WithBot.coe_add]
  congr 1
  linarith only [E.front_le m hx h₀,E.front_le m h₀ hx]

theorem back_eq :
    ∃ d : ℝ, ∀ x, NearZero T.r T.w₀ x → B.departure T B.y x = A.departure T z x + d := by
  have h₀ : NearZero T.r T.w₀ 0 := by
    unfold NearZero
    rw [Int.cast_zero,abs_zero]
    exact mul_nonneg T.gate_pos.le T.W_pos.le
  refine ⟨B.departure T B.y 0 - A.departure T z 0,fun x hx => ?_⟩
  have hh := E.back_le hx h₀
  have hh' := E.back_le h₀ hx
  unfold World.backCost at hh hh'
  linarith only [hh,hh']

end Change

end
end KPZ.Matching
