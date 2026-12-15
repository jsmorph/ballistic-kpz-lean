module

public import KPZ.Matching.Maxima
public import KPZ.Response.AllFillings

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

structure Covers (T : Scale) (w : Window) : Prop where
  radius : (w.radius:ℝ) = T.r
  height : (w.height:ℝ) = T.gate
  width : w.width = ⌊T.D*T.W⌋₊
  gate : w.gate = ⌊T.w₀*T.W⌋₊

variable {w : Window}

theorem near_iff {d : ℝ} (hd : 0 ≤ d) :
    x ∈ window i ⌊d*T.W⌋₊ ↔ NearZero T.r d (x-i) := by
  rw [mem_window,Nat.le_floor_iff (mul_nonneg hd T.W_pos.le)]
  simp [NearZero]

theorem Covers.at_gate (h : Covers T w) :
    x ∈ window i w.gate ↔ NearZero T.r T.w₀ (x-i) := by
  rw [h.gate]
  exact near_iff T.gate_pos.le

theorem Covers.in_box (h : Covers T w) :
    x ∈ window i w.width ↔ NearZero T.r T.D (x-i) := by
  rw [h.width]
  exact near_iff (zero_le_one.trans T.D_one)

theorem Covers.inside {p : List Move} (h : Covers T w)
    (hp : Boxed T.r T.D (x-i) p) : inside (window i w.width) x p := by
  apply inside.of_visits
  rintro z ⟨u,v,he,rfl⟩
  exact h.in_box.mpr (hp ⟨u,v,he,by rw [sub_eq_add_neg,endpoint_shift,sub_eq_add_neg]⟩)

theorem Seed.fits_gate (P : Seed T A) (h : Covers T w) : Coordinates.fits N w.height A.c := by
  unfold Coordinates.fits
  rw [h.height]
  have hu : -A.c.2 ≤ -8*(T.r:ℝ) := P.room.left
  exact ⟨by linarith only [hu,T.gate_le,T.real_pos],
    le_trans (by linarith only [T.gate_le,T.real_pos]) P.room.right⟩

theorem Change.agree (E : Change P Q s y z) (h : Covers T w) :
    Agree A.e B.e N w (A.c,z) (B.c,B.y) := by
  have hl (m : Bool) : ∃ d, (A.J m).Prefix (B.J m)
      (frame N w.height (A.c,z)) (frame N w.height (B.c,B.y))
      A.c.1 (B.c.1-A.c.1) w.gate d := by
    obtain ⟨d,hd⟩ := E.front_eq m
    refine ⟨d,fun x hx => ?_⟩
    have hu := hd _ (h.at_gate.mp hx)
    unfold World.arrival at hu
    rw [sub_add_cancel,show x-A.c.1+B.c.1 = x+(B.c.1-A.c.1) from by omega] at hu
    simp only [frame,h.height]
    exact hu
  refine ⟨hl false,hl true,?_⟩
  obtain ⟨d,hd⟩ := E.back_eq
  refine ⟨d,fun x hx => ?_⟩
  have hu := hd _ (h.at_gate.mp hx)
  unfold World.departure at hu
  rw [sub_add_cancel,show x-A.c.1+B.c.1 = x+(B.c.1-A.c.1) from by omega] at hu
  simp only [frame,h.height]
  exact hu

end
end KPZ.Matching
