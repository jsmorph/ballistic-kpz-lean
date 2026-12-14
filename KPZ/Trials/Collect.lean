module

public import KPZ.Trials.Course

@[expose] public section

namespace KPZ.Trials

open MeasureTheory Filter Set Penalty Road Local Junction Tests Activation
open scoped Classical
noncomputable section

variable {c : Setup} {J P T D R r t k m : ℕ} {ω : Inputs} {x y z : Point} {a b u v : ℝ}

variable {F : Filter ℕ} {C : ℕ → Setup} {p : ℝ}
variable {w : Fin k → Point} {H : ℕ}

structure Fits (D R H : ℕ) (w : Fin k → Point) (y : Point) : Prop where
  legs : ∀ i, Lattice.distance 0 (start D w i) +
    R * Lower.span (start D w i) (stop D w y i) ≤ H
  centers : ∀ i, Lattice.distance 0 (w i) + 2*D ≤ H

def cheap (c : Setup) (P H : ℕ) (y : Point) (u : ℝ) :=
  {ω | Travel c P ω 0 y u (c.square 0 H)}

def legFailures (c : Setup) (P R D : ℕ) (a : ℝ) (w : Fin k → Point) (y : Point) :=
  ⋃ i, miss c P R a (start D w i) (stop D w y i)

theorem span_cast (h : x.1 ≤ y.1) : (Lower.span x y:ℝ) = y.1 - (x.1:ℝ) := by
  rw [← Int.cast_sub]
  exact_mod_cast (show (Lower.span x y:ℤ) = y.1-x.1 by unfold Lower.span; omega)

theorem square_subset (c : Setup) (h : Lattice.distance 0 x + D ≤ H) :
    c.square x D ⊆ c.square 0 H :=
  (square_add c (le_refl (Lattice.distance 0 x))).trans (Setup.square_mono h)

namespace Course

variable (h : Course b t D w y)
include h

theorem missed (hl : Legs c P R a b p t) :
    (inputs c.Λ).real (legFailures c P R D a w y) ≤ ((k:ℝ)+1)*p := by
  refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun i _ =>
    hl _ _ (h.duration i) (h.speed i)).trans_eq ?_)
  simp

theorem collect (hf : Fits D R H w y) (hs : Spacing J P) (hr : 0 < r)
    (hd : pad P T ≤ D) (ha : 0 ≤ a) (hu : a*y.1 - k*((r:ℝ)/2) ≤ u)
    (hh : ∀ i, r ≤ c.saving P T (w i) ω) (hl : ω ∉ legFailures c P R D a w y)
    (he : ∀ i, ω ∉ expensive c P D r (w i)) :
    ω ∈ cheap c P H y u := by
  have leg (i) : Travel c P ω (start D w i) (stop D w y i)
      (a*((stop D w y i).1 - ((start D w i).1:ℝ))) (c.square 0 H) := by
    rw [← span_cast (h.ordered i)]
    exact (travel_of_not_miss (h.ordered i) (fun h => hl (mem_iUnion.mpr ⟨i,h⟩))).mono le_rfl
      (square_subset c (hf.legs i))
  have prefixTravel (i : Fin (k+1)) : Travel c P ω 0 (stop D w y i)
      (a*(stop D w y i).1 - i.val*((r:ℝ)/2)) (c.square 0 H) := by
    induction i using Fin.induction with
    | zero => simpa using leg 0
    | succ i ih =>
      have hc := (attach hs hr hd (hh i) (he i)).mono le_rfl (square_subset c (hf.centers i))
      have hn := leg i.succ
      rw [stop_prev] at ih
      rw [start_next] at hn
      apply ((ih.append hc).append hn).mono _ (Subset.refl _)
      simp only [past,future,Int.cast_sub,Int.cast_natCast,Int.cast_add,Fin.val_succ,
        Fin.val_castSucc,Nat.cast_add,Nat.cast_one]
      linarith only [mul_nonneg ha (Nat.cast_nonneg (α := ℝ) D)]
  have hlast := prefixTravel (Fin.last k)
  rw [stop_last,Fin.val_last] at hlast
  exact hlast.mono hu (Subset.refl _)

theorem connects (hf : Fits D R H w y) (hs : Spacing J P) (hr : 0 < r)
    (hd : pad P T ≤ D) (ha : 0 ≤ a) (hu : a*y.1 - k*((r:ℝ)/2) ≤ u)
    (hl : Legs c P R a b (p/(k+1)) t) :
    Connects c P T r w (cheap c P H y u) p (attachmentBound P D) := by
  refine ⟨_,_,_,_,Event.union (fun i => miss_event c P R a (h.ordered i)),?_,?_,
    fun i => expensive_event c P D r (w i),h.attachment_disjoint c hd,
    fun i => expensive_rare c P D hr (w i),?_⟩
  · exact fun j => disjoint_iUnion_right.mpr (h.window_disjoint c hd j)
  · exact (h.missed hl).trans_eq (by field_simp)
  exact fun _ => h.collect hf hs hr hd ha hu

end Course

end
end KPZ.Trials
