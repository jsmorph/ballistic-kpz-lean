module

public import KPZ.Penalty.Maxima
public import KPZ.Penalty.Law

@[expose] public section

namespace KPZ.Penalty

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

variable {Λ n : ℕ}

def reindex (e : ℤ ≃ ℤ) (z : Block n) : Block n := fun i => z i ∘ e
def flipWord (w : Word n) : Word n := Move.flip ∘ w

theorem reindex_law (Λ n : ℕ) (e : ℤ ≃ ℤ) :
    MeasurePreserving (reindex e) (law Λ n) (law Λ n) :=
  measurePreserving_pi _ _ fun _ => relabel_layer Λ e

@[simp] theorem flipWord_twice (w : Word n) : flipWord (flipWord w) = w := by
  funext i
  simp only [flipWord,Function.comp_apply]
  cases w i <;> rfl

@[simp] theorem flip_offset (w : Word n) : offset (flipWord w) = -offset w := by
  have he : List.ofFn (flipWord w) = (List.ofFn w).map Move.flip := by
    rw [List.map_ofFn]
    rfl
  simp only [offset,disp,he]
  simpa using endpoint_flip 0 (List.ofFn w)

theorem reward_translate (Λ : ℕ) (z : Block n) (x a : ℤ) (w : Word n) :
    reward Λ (reindex (Equiv.addRight a) z) x w = reward Λ z (x+a) w := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [reward_succ,reward_succ]
    change pay Λ (z 0) (x+a) (w 0) +
      reward Λ (reindex (Equiv.addRight a) (Fin.tail z)) ((w 0).dest x) (Fin.tail w) = _
    rw [ih,dest_zero (w 0) x,dest_zero (w 0) (x+a),add_right_comm x ((w 0).dest 0)]

theorem reward_flip (Λ : ℕ) (z : Block n) (x : ℤ) (w : Word n) :
    reward Λ (reindex (Equiv.neg ℤ) z) x w = reward Λ z (-x) (flipWord w) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [reward_succ,reward_succ]
    change pay Λ (z 0) (-x) (w 0) +
      reward Λ (reindex (Equiv.neg ℤ) (Fin.tail z)) ((w 0).dest x) (Fin.tail w) =
        pay Λ (z 0) (-x) (w 0).flip +
          reward Λ (Fin.tail z) ((w 0).flip.dest (-x)) (flipWord (Fin.tail w))
    rw [ih]
    have hd : -((w 0).dest x) = (w 0).flip.dest (-x) := by
      cases w 0 <;> simp [Move.flip,Move.dest] <;> omega
    rw [hd]
    cases w 0 <;> rfl

theorem gain_translate (Λ : ℕ) (z : Block n) (x y a : ℤ) :
    gain Λ (reindex (Equiv.addRight a) z) x y = gain Λ z (x+a) (y+a) := by
  unfold gain
  congr 1
  ext t
  simp only [Set.mem_image,Set.mem_ofPred_eq,reward_translate,
    show ∀ d, x+a+d = y+a ↔ x+d = y by intro d; omega]

theorem gain_flip (Λ : ℕ) (z : Block n) (x y : ℤ) :
    gain Λ (reindex (Equiv.neg ℤ) z) x y = gain Λ z (-x) (-y) := by
  unfold gain
  congr 1
  ext t
  simp only [Set.mem_image,Set.mem_ofPred_eq,reward_flip]
  constructor <;> rintro ⟨w,hw,he⟩
  · exact ⟨flipWord w,by rw [flip_offset]; omega,he⟩
  · exact ⟨flipWord w,by rw [flip_offset]; omega,by rw [flipWord_twice,he]⟩

theorem tilt_translate (Λ : ℕ) (z : Block n) (x a : ℤ) (p : ℝ) :
    tilt Λ (reindex (Equiv.addRight a) z) x p = tilt Λ z (x+a) p := by
  simp only [tilt,reward_translate]

theorem tilt_flip (Λ : ℕ) (z : Block n) (x : ℤ) (p : ℝ) :
    tilt Λ (reindex (Equiv.neg ℤ) z) x p = tilt Λ z (-x) (-p) := by
  unfold tilt
  congr 1
  ext t
  simp only [Set.mem_range,reward_flip]
  constructor <;> rintro ⟨w,he⟩ <;> exact ⟨flipWord w,by simpa using he⟩

end
end KPZ.Penalty
