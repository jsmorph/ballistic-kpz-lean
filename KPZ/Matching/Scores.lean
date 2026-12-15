module

public import KPZ.Matching.Cross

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

namespace World

def arrival (A : World N) (T : Scale) (m : Bool) (y : Input) (x : ℤ) :=
  (A.J m).arrive (x+A.c.1) (field A.c.1 y (A.first,-T.gate))

def departure (A : World N) (T : Scale) (y : Input) (x : ℤ) :=
  flatLevel (x+A.c.1) (field A.c.1 y (T.gate,A.last))

def frontCost (A : World N) (T : Scale) (m : Bool) (y : Input) (x : ℤ) : ℝ :=
  (A.arrival T m y x).unbotD 0 - speed*(-T.gate-A.first) - A.level m + A.ref

def backCost (A : World N) (T : Scale) (y : Input) (x : ℤ) : ℝ :=
  A.departure T y x - speed*(A.last-T.gate) - A.ref

theorem Front.before (h : A.Front m y (-T.gate) x g) (hy : A.At T.S y) :
    A.arrival T m y x ≠ ⊥ ∧ g ≤ A.frontCost T m y x := by
  obtain ⟨i,hi,p,hp,he,rfl⟩ := h
  have hu : ↑((score p:ℝ)+(A.J m).reward i) ≤ A.arrival T m y x :=
    le_arrive hy (horizons_start _ _ _) (horizons_subset _ _ _ T.neg_height)
      hi hp (by rw [add_sub_cancel_right]; exact he)
  have hn := ((WithBot.bot_lt_coe _).trans_le hu).ne'
  refine ⟨hn,?_⟩
  obtain ⟨v,hv⟩ := WithBot.ne_bot_iff_exists.mp hn
  rw [← hv,WithBot.coe_le_coe] at hu
  rw [frontCost,← hv,WithBot.unbotD_coe,earned]
  linarith only [hu]

theorem front_at (hy : A.At T.S y) (h : A.arrival T m y x ≠ ⊥) :
    A.Front m y (-T.gate) x (A.frontCost T m y x) := by
  obtain ⟨v,hv⟩ := WithBot.ne_bot_iff_exists.mp h
  obtain ⟨i,hi,w,hw,he,hs⟩ := arrive_at hy (horizons_start _ _ _)
    (horizons_subset _ _ _ T.neg_height) hv.symm
  rw [add_sub_cancel_right] at he
  refine ⟨i,hi,w,hw,he,?_⟩
  rw [frontCost,← hv,WithBot.unbotD_coe,earned]
  linarith only [hs]

theorem Back.before (h : A.Back y T.gate x g) (hy : A.At T.S y) :
    g ≤ A.backCost T y x := by
  obtain ⟨p,hp,rfl⟩ := h
  have hu : (score p:ℝ) ≤ A.departure T y x :=
    le_flat hy (horizons_subset _ _ _ T.height) (horizons_stop _ _ _)
      (by rw [add_sub_cancel_right]; exact hp)
  rw [earned,backCost]
  linarith only [hu]

theorem back_at (hy : A.At T.S y) (x : ℤ) :
    A.Back y T.gate x (A.backCost T y x) := by
  obtain ⟨w,hw,he⟩ := flat_at hy (horizons_subset _ _ _ T.height)
    (horizons_stop _ _ _) (x+A.c.1) A.c.1
  rw [add_sub_cancel_right] at hw
  exact ⟨w,hw,by rw [earned,he]; rfl⟩

theorem frontCost_eq (h : A.arrival T m y x ≠ ⊥) :
    A.arrival T m y x = ↑(A.frontCost T m y x +
      (speed*(-T.gate-A.first) + A.level m - A.ref)) := by
  obtain ⟨v,hv⟩ := WithBot.ne_bot_iff_exists.mp h
  rw [frontCost,← hv,WithBot.unbotD_coe]
  congr 1
  ring

end World

end
end KPZ.Matching
