module

public import KPZ.Corner.Between
public import KPZ.Corner.Recurrence

@[expose] public section

namespace KPZ.Corner

open Reference
noncomputable section

variable {ι : Type}

def covered (p : ι → Cell) (x : Cell) := ∃ i, p i ≤ x

theorem covered.mono {p : ι → Cell} {x y : Cell} (hx : covered p x) (h : x ≤ y) :
    covered p y := by
  obtain ⟨i,hi⟩ := hx
  exact ⟨i,hi.trans h⟩

theorem between_eq_arrival {q x : Cell} (h : q.2 ≤ x.2) (z : Environment) :
    between q x z = arrival (x.1-q.1,x.2-q.2) (shiftEnv q z) := by
  simp only [between, Prod.le_def, h, and_true, arrival]
  split <;> split <;> first | rfl | omega

variable [Fintype ι] [Nonempty ι] {p : ι → Cell} {x y : Cell} {z : Environment}

def arrivals (p : ι → Cell) (x : Cell) (z : Environment) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => between (p i) x z)

@[fun_prop] theorem continuous_arrivals (p : ι → Cell) (x : Cell) :
    Continuous (arrivals p x) := by
  have he : Finset.univ.sup' Finset.univ_nonempty (fun i => between (p i) x) = arrivals p x :=
    funext fun z => Finset.sup'_apply _ _ z
  rw [← he]
  exact Continuous.finset_sup' _ fun _ _ => continuous_between _ _

theorem arrivals_le {t : ℝ} : arrivals p x z ≤ t ↔ ∀ i, between (p i) x z ≤ t := by
  simp only [arrivals, Finset.sup'_le_iff, Finset.mem_univ, true_implies]

theorem between_le_arrivals (p : ι → Cell) (x : Cell) (z : Environment) (i : ι) :
    between (p i) x z ≤ arrivals p x z :=
  arrivals_le.mp le_rfl i

theorem arrivals_uncovered (hx : ¬covered p x) (z : Environment) : arrivals p x z = 0 := by
  have ht (i : ι) : ¬p i ≤ x := fun h => hx ⟨i,h⟩
  simp [arrivals,between,ht]

theorem arrivals_pos (hz : ∀ i j, 0 < z i j) (hx : covered p x) : 0 < arrivals p x z := by
  obtain ⟨i,hi⟩ := hx
  refine lt_of_lt_of_le ?_ (between_le_arrivals p x z i)
  rw [between_eq_arrival hi.2]
  exact arrival_pos (fun _ _ => hz _ _) (sub_nonneg.mpr hi.1)

theorem arrivals_nonneg (hz : ∀ i j, 0 < z i j) (p : ι → Cell) (x : Cell) :
    0 ≤ arrivals p x z := by
  by_cases hx : covered p x
  · exact (arrivals_pos hz hx).le
  exact (arrivals_uncovered hx z).symm.le

theorem arrivals_lt (hz : ∀ i j, 0 < z i j) (hx : covered p x) (h : x < y) :
    arrivals p x z < arrivals p y z := by
  obtain ⟨i,_,he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i => between (p i) x z)
  rw [arrivals,he]
  by_cases hi : p i ≤ x
  · refine lt_of_lt_of_le ?_ (between_le_arrivals p y z i)
    rw [between_eq_arrival hi.2, between_eq_arrival (hi.trans h.le).2]
    refine arrival_lt (fun _ _ => hz _ _) (sub_nonneg.mpr hi.1) ?_
    have h₁ := h.le.1
    have h₂ := h.le.2
    have h₃ := hi.2
    refine ⟨⟨by dsimp; omega, by dsimp; omega⟩, fun he => h.not_ge ?_⟩
    have hr := he.1
    have hs := he.2
    dsimp at hr hs
    exact ⟨by omega, by omega⟩
  rw [between, ite_eq_right hi]
  exact arrivals_pos hz (hx.mono h.le)

end

end KPZ.Corner
