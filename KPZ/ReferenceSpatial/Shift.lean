module

public import KPZ.Reference.Terminal

@[expose] public section

namespace KPZ.ReferenceSpatial

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability Reference Set

variable {i j k l : ℤ} {n m r s t : ℕ} {a b c d p q u v x y h A B C D K M R : ℝ}
  {z z' : Environment}
open Response (walk)
variable {β : Rate}

def moveField (k : ℤ) (z : Environment) : Environment := fun t => move k (z t)

theorem moveField_law (k : ℤ) : MeasurePreserving (moveField k) field field :=
  iid_map (iid (expMeasure 1)) fun _ => move_law _ _

def moveState (k : ℤ) := Prod.map (move k) (moveField k)

theorem moveState_law (β : Rate) (k : ℤ) :
    MeasurePreserving (moveState k) (process β) (process β) :=
  (move_law _ _).prod (moveField_law _)

theorem height_move (w : State) (m : ℕ) (i j : ℤ) :
    Reference.height m (moveState i w) j =
      Reference.height m w (j+i) - walk i w.1 := by
  induction m generalizing j with
  | zero =>
    simp only [Reference.height,ascend,Reference.profile,add_zero]
    exact Response.walk_translate i w.1 j
  | succ m ih =>
    simp only [Reference.height,ascend,Reference.up,forward] at ih ⊢
    rw [ih,ih,max_sub_sub_right,show j-1+i=j+i-1 by ring]
    change _ + w.2 m (j+i) - _ = _
    ring

theorem point_move (z : Environment) (m : ℕ) (i j k : ℤ) :
    Reference.point (moveField i z) j m k = Reference.point z (j+i) m (k+i) := by
  induction m generalizing k with
  | zero => simp [Reference.point]
  | succ m ih =>
    simp only [Reference.point,ih,moveField,move,show k-1+i=k+i-1 by ring,
      show (k+i=j+i) ↔ k=j by omega,
      show (k+i=j+i+(m:ℤ)+1) ↔ k=j+m+1 by omega]

@[fun_prop] theorem measurable_back (m : ℕ) (i : ℤ) :
    Measurable (fun w : State => backValue m w i) := by
  have := (backEnv_law m).measurable
  unfold backValue Reference.height
  fun_prop

theorem back_add (w : State) (h : i ≤ j) (h' : j ≤ i+s) (t : ℕ) :
    Reference.point w.2 i s j + backValue t (w.1,delay s w.2) j ≤ backValue (s+t) w i := by
  obtain ⟨k,⟨ha,hb⟩,he⟩ := back_max (w.1,delay s w.2) t j
  have hh := back_lower (m := s+t) (i := i) w
    (show k ∈ Icc i (i+↑(s+t:ℕ)) by rw [mem_Icc];omega)
  have hi := point_split_lower w.2 h h' ha hb
  dsimp only at he
  linarith only [he,hh,hi]

end
end KPZ.ReferenceSpatial
