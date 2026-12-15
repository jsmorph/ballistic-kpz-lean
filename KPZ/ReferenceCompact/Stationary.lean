module

public import KPZ.ReferenceSpatial.Monge
public import KPZ.ReferenceSpatial.Shift
public import KPZ.ReferenceShape.Tilt

@[expose] public section

namespace KPZ.ReferenceCompact

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability Reference ReferenceSpatial ReferenceShape Set Comparison.Endpoint
open Response (walk)

variable {i j k l : ℤ} {n m r s t : ℕ} {a b c d p q u v x y h A B C D K M R : ℝ}
  {z z' : Environment}
variable {α β : Rate} {w : State}

def slice (m : ℕ) (j : ℤ) := moveState j ∘ tick^[m]

theorem slice_law (β : Rate) (m : ℕ) (j : ℤ) :
    MeasurePreserving (slice m j) (process β) (process β) :=
  (moveState_law β j).comp ((tick_law β).iterate m)

theorem future_row (w : State) (m : ℕ) (r : ℕ) :
    (tick^[m] w).2 r = delay m w.2 r := by
  have hv := future (anchored w) m (r:ℤ) (by omega)
  rw [noise,iterate_state,add_comm] at hv
  exact hv

theorem future_height (w : State) (m : ℕ) (j : ℤ) (r : ℕ) (k : ℤ) :
    ascend r (Reference.height m w) (delay m w.2) (k+j) =
      Reference.height r (slice m j w) k + Reference.height m w j := by
  have he (F : Row) : ascend r F (delay m w.2) = ascend r F (tick^[m] w).2 := by
    induction r with
    | zero => rfl
    | succ r ih => rw [ascend,ascend,ih,future_row]
  rw [he,slice,Function.comp_apply,height_move,height_eq m,ascend_shift]
  unfold Reference.height Reference.profile
  ring

theorem height_point (w : State) (hi : i ∈ Icc (j-m) j) :
    walk i w.1 + Reference.point w.2 i m j ≤ Reference.height m w j := by
  simpa only [Reference.height,Reference.profile,add_zero] using
    point_lower (Reference.profile w.1 0) w.2 hi

theorem stationary_compare (hm : j ∈ Icc 0 (m:ℤ)) (hl : l ∈ Icc 0 (m:ℤ))
    (hi : i ∈ Icc (j-m) j) (hs : (0 ≤ i ∧ j ≤ l) ∨ (i ≤ 0 ∧ l ≤ j))
    (he : Reference.height m w j = walk i w.1 + Reference.point w.2 i m j) :
    Reference.point w.2 0 m l + Reference.height m w j ≤
      Reference.point w.2 0 m j + Reference.height m w l := by
  obtain ⟨h₁,h₂⟩ := hi
  obtain ⟨h₃,h₄⟩ := hm
  obtain ⟨h₅,h₆⟩ := hl
  have hp := height_point w (show i ∈ Icc (l-m) l by rw [mem_Icc];omega)
  rcases hs with ⟨ha,hb⟩|⟨ha,hb⟩
  · have hh := monge w.2 ha h₂ hb (by omega : l ≤ (0:ℤ)+m)
    linarith only [he,hp,hh]
  have hh := monge w.2 ha h₅ hb (by omega : j ≤ i+m)
  linarith only [he,hp,hh]

theorem stationary_segment (hm : j ∈ Icc 0 (m:ℤ)) (hl : l ∈ Icc 0 (m:ℤ))
    (hi : i ∈ Icc (j-m) j) (hs : (0 ≤ i ∧ j ≤ l) ∨ (i ≤ 0 ∧ l ≤ j))
    (he : Reference.height m w j = walk i w.1 + Reference.point w.2 i m j)
    (hk : l ∈ Icc (k+j-r) (k+j))
    (hu : Reference.height r (slice m j w) k ≤ R) :
    Reference.point w.2 0 m l + Reference.point (delay m w.2) l r (k+j) ≤ Reference.point w.2 0 m j + R := by
  have hp := point_lower (Reference.height m w) (delay m w.2) hk
  rw [future_height] at hp
  linarith only [stationary_compare hm hl hi hs he,hp,hu]

end
end KPZ.ReferenceCompact
