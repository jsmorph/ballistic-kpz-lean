module

public import KPZ.Trials.Leg

@[expose] public section

namespace KPZ.Trials

open MeasureTheory Filter Set Penalty Road Local Junction Tests Activation
open scoped Classical
noncomputable section

variable {c : Setup} {J P T D R r t k m : ℕ} {ω : Inputs} {x y z : Point} {a b u v : ℝ}

variable {F : Filter ℕ} {C : ℕ → Setup} {p : ℝ}
variable {w : Fin k → Point} {H : ℕ}

def start (D : ℕ) (w : Fin k → Point) : Fin (k+1) → Point :=
  Fin.cases 0 fun i => future D (w i)

def stop (D : ℕ) (w : Fin k → Point) (y : Point) : Fin (k+1) → Point :=
  Fin.lastCases y fun i => past D (w i)

@[simp] theorem start_first (D : ℕ) (w : Fin k → Point) : start D w 0 = 0 := by
  simp [start]

@[simp] theorem start_next (D : ℕ) (w : Fin k → Point) (i : Fin k) :
    start D w i.succ = future D (w i) := by simp [start]

@[simp] theorem stop_last (D : ℕ) (w : Fin k → Point) (y : Point) :
    stop D w y (Fin.last k) = y := by simp [stop]

@[simp] theorem stop_prev (D : ℕ) (w : Fin k → Point) (y : Point) (i : Fin k) :
    stop D w y i.castSucc = past D (w i) := by simp [stop]

structure Course (b : ℝ) (t D : ℕ) (w : Fin k → Point) (y : Point) : Prop where
  gap : ∀ i, (start D w i).1 + t ≤ (stop D w y i).1
  speed : ∀ i, |((stop D w y i).2:ℝ) - (start D w i).2| ≤
    b * Lower.span (start D w i) (stop D w y i)

namespace Course

variable (h : Course b t D w y)
include h

theorem ordered (i : Fin (k+1)) : (start D w i).1 ≤ (stop D w y i).1 :=
  le_trans (le_add_of_nonneg_right (Int.natCast_nonneg t)) (h.gap i)

theorem duration (i : Fin (k+1)) : t ≤ Lower.span (start D w i) (stop D w y i) := by
  have := h.gap i
  unfold Lower.span
  omega

theorem start_mono : Monotone fun i => (start D w i).1 := by
  refine Fin.monotone_iff_le_succ.mpr fun i => ?_
  have := h.ordered i.castSucc
  simp only [stop_prev,start_next,past,future] at this ⊢
  omega

theorem stop_mono : Monotone fun i => (stop D w y i).1 := by
  refine Fin.monotone_iff_le_succ.mpr fun i => ?_
  have := h.ordered i.succ
  simp only [stop_prev,start_next,past,future] at this ⊢
  omega

theorem before {i : Fin (k+1)} {j : Fin k} (hij : i ≤ j.castSucc) :
    (stop D w y i).1 ≤ (w j).1 - D := by
  simpa only [stop_prev,past] using h.stop_mono hij

theorem after {i : Fin (k+1)} {j : Fin k} (hij : j.succ ≤ i) :
    (w j).1 + D ≤ (start D w i).1 := by
  simpa only [start_next,future] using h.start_mono hij

theorem spaced {i j : Fin k} (hij : i < j) : (w i).1 + D ≤ (w j).1 - D := by
  have h₁ := h.before (i := i.succ) (j := j) (show i.val+1 ≤ j.val from hij)
  have h₂ := h.ordered i.succ
  simpa only [start_next,future] using h₂.trans h₁

theorem duration_le (i : Fin (k+1)) :
    Lower.span (start D w i) (stop D w y i) ≤ y.1.toNat := by
  have h₁ := h.start_mono (Fin.zero_le i)
  have h₂ := h.stop_mono (Fin.le_last i)
  simp only [start_first,stop_last,Prod.fst_zero] at h₁ h₂
  unfold Lower.span
  omega

theorem window_disjoint (c : Setup) (hd : pad P T ≤ D) (j : Fin k) (i : Fin (k+1)) :
    Disjoint (support c P T (w j)) (window c P (start D w i) (stop D w y i)) := by
  have := pad_large P T
  rcases le_or_gt i j.castSucc with hij|hij
  · have := h.before hij
    apply window_left
    omega
  have := h.after (Fin.castSucc_lt_iff_succ_le.mp hij)
  apply window_right
  omega

theorem attachment_disjoint (c : Setup) (hd : pad P T ≤ D) (i j : Fin k) (hne : j ≠ i) :
    Disjoint (support c P T (w j)) (box c.f (c.base (w i)) (D+Junction.radius P)) := by
  have hb := pad_large P T
  have hr : Junction.radius P ≤ nodeRadius P := by unfold nodeRadius Junction.radius; omega
  refine disjoint_left.mpr fun p hp hq => ?_
  have hx := c.base_near.mp (box_add hp (box_symm hq))
  have hy := (distance_bounds.mp hx).1
  rw [abs_le] at hy
  rcases lt_or_gt_of_ne hne with hk|hk
  · have := h.spaced hk
    omega
  have := h.spaced hk
  omega

end Course

end
end KPZ.Trials
