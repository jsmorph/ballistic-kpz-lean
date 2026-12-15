module

public import KPZ.Corner.Between
import KPZ.Corner.Recurrence

@[expose] public section

namespace KPZ.Corner

open Reference (Environment)
open ReferenceSpatial ReferenceCompact
noncomputable section

variable {p q x y : Cell} {z : Environment}

theorem between_eq (h : p ≤ x) (z : Environment) :
    between p x z = z (p.1+p.2-1) p.1 +
      Reference.point (advance (p.1+p.2) z) p.1 (x.1+x.2-(p.1+p.2)).toNat x.1 +
      2*((x.1:ℝ)+x.2-p.1-p.2) := by
  have h₁ := h.1
  have h₂ := h.2
  have hs : shiftEnv p z = moveField p.1 (advance (p.1+p.2) z) := by
    funext i j
    change z (i+p.1+p.2) (j+p.1) = z (p.1+p.2+i) (j+p.1)
    rw [show i+p.1+p.2 = p.1+p.2+i by omega]
  rw [between,ite_eq_left h,passage,hs,point_move,zero_add,
    Int.toNat_of_nonneg (sub_nonneg.mpr h₁),sub_add_cancel,
    show (x.1-p.1).toNat+(x.2-p.2) = (x.1+x.2-(p.1+p.2)).toNat by omega]
  have ht : ((x.1-p.1).toNat:ℝ) = (x.1:ℝ)-p.1 := by
    exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr h₁)
  rw [ht,Nat.cast_sub h₂,show (x.1:ℝ)-p.1+(x.2-p.2) = x.1+x.2-p.1-p.2 by ring]
  simp [moveField,Reference.move,advance,sub_eq_add_neg]

private theorem weight_le (hz : ∀ i j, 0 ≤ z i j) (h : p ≤ q) :
    z (q.1+q.2-1) q.1 ≤ between p q z := by
  let d : Cell := (q.1-p.1,q.2-p.2)
  have hn : ∀ i j, 0 ≤ shiftEnv p z i j := fun i j => hz _ _
  have hd : 0 ≤ d.1 := sub_nonneg.mpr h.1
  have he : between p q z = arrival d (shiftEnv p z) := by
    rw [between,ite_eq_left h,arrival,ite_eq_right hd.not_gt]
  have hp : 0 ≤ previous d (shiftEnv p z) := by
    apply le_max_of_le_left
    unfold arrival
    split
    · exact le_rfl
    refine le_trans ?_ (passage_mono hn (Nat.zero_le _) (Nat.zero_le _))
    simpa [passage,Reference.point] using hn (-1) 0
  have hc := h.2
  rw [he,recurrence hn hd]
  apply le_add_of_nonneg_of_le hp
  unfold shiftEnv d
  dsimp only
  rw [sub_add_cancel,show q.1-p.1+↑(q.2-p.2)-1+p.1+p.2 = q.1+q.2-1 by omega]

theorem between_mono (hz : ∀ i j, 0 ≤ z i j) (hp : p ≤ q) (hq : q ≤ x) (hx : x ≤ y) :
    between q x z ≤ between p y z := by
  have h₁ := hp.2
  have h₂ := hq.2
  have h₃ := hp.1
  have h₄ := hq.1
  let r := (q.1+q.2-(p.1+p.2)).toNat
  let s := (x.1+x.2-(q.1+q.2)).toNat
  have hv := point_split_lower (s := r) (t := s) (advance (p.1+p.2) z)
    h₃ (by unfold r; omega) h₄ (by unfold s; omega)
  have he : delay r (advance (p.1+p.2) z) = advance (q.1+q.2) z := by
    funext i j
    simp only [delay,advance]
    rw [show p.1+p.2+(r+i) = q.1+q.2+i by unfold r; omega]
  rw [he,show r+s = (x.1+x.2-(p.1+p.2)).toNat by unfold r s; omega] at hv
  have hw := weight_le hz hp
  refine le_trans (b := between p x z) ?_ ?_
  · rw [between_eq hp] at hw
    rw [between_eq hq,between_eq (hp.trans hq)]
    unfold r s at hv
    linarith only [hw,hv]
  rw [between,ite_eq_left (hp.trans hq),between,ite_eq_left (hp.trans (hq.trans hx))]
  exact passage_mono (fun i j => hz _ _)
    (Int.toNat_le_toNat (sub_le_sub hx.1 le_rfl)) (Nat.sub_le_sub_right hx.2 _)

end
end KPZ.Corner
