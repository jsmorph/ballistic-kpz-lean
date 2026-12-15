module

public import KPZ.ReferenceSpatial.Split
public import KPZ.Reference.ReverseLaw

@[expose] public section

namespace KPZ.Reference

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability

open ReferenceSpatial Set
open Response (walk)

variable {i k l : ℤ} {m : ℕ}

def backEnv (m : ℕ) (z : Environment) : Environment :=
  fun t i => z ((m:ℤ)-1-t) (-i)

theorem backEnv_law (m : ℕ) : MeasurePreserving (backEnv m) field field := by
  have ht : MeasurePreserving (fun z : Environment => fun t => z ((m:ℤ)-1-t)) field field :=
    ⟨by fun_prop,Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : ℤ => iid (expMeasure 1))
      (f := fun t : ℤ => (m:ℤ)-1-t) (by intro i j hij; dsimp at hij; omega)⟩
  have hx : MeasurePreserving (fun x : Row => fun i => x (-i))
      (iid (expMeasure 1)) (iid (expMeasure 1)) :=
    ⟨by fun_prop,Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : ℤ => expMeasure 1) (Equiv.neg ℤ).injective⟩
  exact (iid_map _ (fun _ => hx)).comp ht

def endReward (x : Row) (k : ℤ) := max (walk (-k-1) x) (walk (-k) x)

def backValue (m : ℕ) (w : State) (i : ℤ) :=
  height (m+1) (w.1,backEnv m w.2) (-i) - w.2 (-1) i + 2

theorem back_identity (m : ℕ) (w : State) (i : ℤ) :
    backValue m w i =
      max (height m (w.1,backEnv m w.2) (-i-1)) (height m (w.1,backEnv m w.2) (-i)) := by
  simp only [backValue,height,ascend,up,forward,backEnv,neg_neg,
    show (m:ℤ)-1-m = -1 by ring]
  ring

theorem back_zero (w : State) (i : ℤ) : backValue 0 w i = endReward w.1 i := by
  simp [back_identity,height,ascend,profile,endReward]

def branches (m : ℕ) (w : State) (i : ℤ) :=
  w.2 0 i - 2 + backValue m (w.1,delay 1 w.2) i

theorem branch (m : ℕ) (w : State) (i : ℤ) :
    branches m w i = height (m+1) (w.1,backEnv (m+1) w.2) (-i) := by
  have he : backEnv m (delay 1 w.2) = backEnv (m+1) w.2 := by
    funext t j
    change w.2 ((1:ℕ) + ((m:ℤ)-1-t)) (-j) = w.2 (↑(m+1:ℕ)-1-t) (-j)
    rw [show ↑(1:ℕ) + ((m:ℤ)-1-t) = (↑(m+1:ℕ)-1-t) by omega]
  simp only [branches,backValue,he]
  rw [show delay 1 w.2 (-1) = w.2 0 by
    change w.2 ((1:ℕ)+(-1:ℤ)) = _
    norm_num]
  ring

theorem back_succ (m : ℕ) (w : State) (i : ℤ) :
    backValue (m+1) w i = max (branches m w (i+1)) (branches m w i) := by
  rw [back_identity,branch,branch,neg_add,sub_eq_add_neg]

theorem point_one (z : Environment) (i k : ℤ) :
    point z i 1 k = z 0 k-2 := by
  simp [point]

theorem back_lower (w : State) (h : k ∈ Icc i (i+m)) :
    endReward w.1 k + point w.2 i m k ≤ backValue m w i := by
  induction m generalizing w i with
  | zero =>
    rw [mem_Icc] at h
    rw [show k = i by omega,back_zero]
    simp [point]
  | succ m ih =>
    rw [back_succ,add_comm m 1]
    obtain ⟨f,hf⟩ := optimal w.2 h.1 h.2
    rw [add_comm m 1] at hf
    obtain ⟨h₁,h₂⟩ := hf.split
    have he := hf.score
    rw [price_split,h₁.score,h₂.score,point_one] at he
    have ht := ih (w.1,delay 1 w.2) h₂.ends
    have hu : endReward w.1 k + point w.2 i (1+m) k ≤ branches m w (f 1) := by
      unfold branches
      dsimp only at ht
      linarith only [ht,he]
    have ht := h₁.ends
    rcases show f 1 = i+1 ∨ f 1 = i by omega with hs|hs
    · exact le_max_of_le_left (hs ▸ hu)
    exact le_max_of_le_right (hs ▸ hu)

theorem back_max (w : State) (m : ℕ) (i : ℤ) :
    ∃ k ∈ Icc i (i+m), backValue m w i = endReward w.1 k + point w.2 i m k := by
  induction m generalizing w i with
  | zero => exact ⟨i,by simp,by simp [back_zero,point]⟩
  | succ m ih =>
    have hu : ∃ r, (r = i+1 ∨ r = i) ∧ backValue (m+1) w i = branches m w r := by
      rw [back_succ]
      rcases max_choice (branches m w (i+1)) (branches m w i) with h|h
      · exact ⟨_,Or.inl rfl,h⟩
      exact ⟨_,Or.inr rfl,h⟩
    obtain ⟨r,hr,hv⟩ := hu
    obtain ⟨k,⟨hl,hh⟩,he⟩ := ih (w.1,delay 1 w.2) r
    have hk : k ∈ Icc i (i+↑(m+1 : ℕ)) := by rw [mem_Icc]; omega
    refine ⟨k,hk,le_antisymm ?_ (back_lower _ hk)⟩
    have h := point_split_lower w.2 (show i ≤ r by omega)
      (show r ≤ i+↑(1 : ℕ) by omega) hl hh
    rw [point_one,add_comm 1 m] at h
    rw [hv,branches,he]
    dsimp only
    linarith only [h]

end
end KPZ.Reference
