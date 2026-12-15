module

public import KPZ.FreeWindow.Join
public import KPZ.FreeWindow.Theorem

@[expose] public section

namespace KPZ.FreeWindow

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section

open Intervals ClockPath BoxBounds Records

variable {b m R ε A c a d e f u v q K p : ℝ} {D B : Box} {w : ℝ → Slice}
  {i j : ℤ} {s n k k₀ L : ℕ} {r : History} {π : ℝ → ℤ} {g : ℝ → ℕ}

open Response HeightMoments

variable {P : ℝ → List Move} {l : List Move} {z H : ℝ}

theorem Follows.slide (h : Follows w b c R a d i l) (H : ℝ) :
    Follows (fun t => w (H+t)) b (c+b*H) R (a-H) (d-H) i l := by
  obtain ⟨P,hp,hx,rfl⟩ := h
  refine ⟨fun t => P (H+t),⟨?_,?_⟩,?_,by simp⟩
  · rw [add_sub_cancel,hp.start]
  · intro u v hu huv hv
    exact hp.portion _ _ (by linarith : a ≤ H+u) (by linarith) (by linarith : H+v ≤ d)
  · rintro u ⟨hu,hv⟩
    rw [show c+b*H+b*(u-0) = c+b*(H+u-0) by ring]
    exact hx (H+u) ⟨by linarith,by linarith⟩

theorem sliding :
    Follows (fun t => w (H+t)) b 0 R a d i l ↔
    Follows w b (-(b*H)) R (H+a) (H+d) i l := by
  constructor
  · intro h
    simpa [mul_neg,sub_neg_eq_add,add_comm a H,add_comm d H] using h.slide (-H)
  · intro h
    simpa using h.slide H

def loss (b m : ℝ) (i : ℤ) (l : List Move) (t : ℝ) :=
  profile b*t + m*((endpoint i l:ℝ)-i-b*t) - score l

def Breach (w : ℝ → Slice) (b c R m z T : ℝ) :=
  ∃ a d : ℝ, 0 ≤ a ∧ a ≤ d ∧ d ≤ T ∧
    Fixed w b c R a d (fun i l => loss b m i l (d-a) < -z)

theorem defect_eq (hp : Trajectory w a d i P) (b m : ℝ) :
    defect b m (site i P) (gain P) a d = loss b m i (P d) (d-a) := by
  simp only [defect,site,gain,hp.start,loss,endpoint,score,Nat.cast_zero,sub_zero]

theorem bad_iff (b H R z : ℝ) (ξ : Timeline) :
    Bad b H R z ξ ↔
      Breach (clocksAt (timeShift (-H) ξ)) b (-(b*H)) R (slopePlus b) z (2*H) ∨
      Breach (clocksAt (timeShift (-H) ξ)) b (-(b*H)) R (slopeMinus b) z (2*H) := by
  let w := clocksAt (timeShift (-H) ξ)
  constructor
  · rintro ⟨a,d,i,P,ha,had,hd,hp,hx,hf⟩
    have h (m : ℝ) (hm : defect b m (site i P) (gain P) a d < -z) :
        Breach w b (-(b*H)) R m z (2*H) := by
      have ht : Follows (fun t => w (H+t)) b 0 R a d i (P d) := ⟨P,hp,hx,rfl⟩
      obtain ⟨Q,hq,hy,he⟩ := sliding.mp ht
      refine ⟨H+a,H+d,by linarith,by linarith,by linarith,i,Q,hq,hy,?_⟩
      rw [defect_eq hp] at hm
      simpa only [he,add_sub_add_left_eq_sub] using hm
    exact hf.imp (h _) (h _)
  intro h
  have g (m : ℝ) (hm : m = slopePlus b ∨ m = slopeMinus b)
      (h : Breach w b (-(b*H)) R m z (2*H)) : Bad b H R z ξ := by
    obtain ⟨a,d,ha,had,hd,i,P,hp,hx,hf⟩ := h
    have ht : Follows w b (-(b*H)) R (H+(a-H)) (H+(d-H)) i (P d) := by
      rw [add_sub_cancel,add_sub_cancel]
      exact ⟨P,hp,hx,rfl⟩
    obtain ⟨Q,hq,hy,he⟩ := sliding.mpr ht
    refine ⟨a-H,d-H,i,Q,by linarith,by linarith,by linarith,hq,hy,?_⟩
    have h₀ : defect b m (site i Q) (gain Q) (a-H) (d-H) < -z := by
      rw [defect_eq hq,he,sub_sub_sub_cancel_right]
      exact hf
    rcases hm with rfl|rfl
    · exact .inl h₀
    exact .inr h₀
  exact h.elim (g _ (.inl rfl)) (g _ (.inr rfl))

end
end KPZ.FreeWindow
