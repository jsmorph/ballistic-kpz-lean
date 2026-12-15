module

public import KPZ.Response.MeetingRates

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals Calibration Fields Diameter

namespace Late

open Exposure Meeting

/-- The charged panels cover [a,a+n*t].  The two end panels
retain a common selected path on the full interval [0,N]. -/
def times (a N t : ℝ≥0) (n : ℕ) : Fin (n+3) → ℝ≥0 :=
  Fin.cons 0 (Fin.snoc (fun i : Fin (n+1) => a + i.val*t) N)

def core (n : ℕ) : Finset (Fin (n+2)) :=
  (panels n).map (Fin.succEmb _)

theorem core_card (n : ℕ) : (core n).card = n := by simp [core,panels_card]

variable {a N t : ℝ≥0} {n : ℕ}

theorem start (a N t : ℝ≥0) (n : ℕ) : times a N t n 0 = 0 := Fin.cons_zero _ _

theorem finish (a N t : ℝ≥0) (n : ℕ) :
    times a N t n (Fin.last (n+2)) = N := by
  rw [← Fin.succ_last,times,Fin.cons_succ,Fin.snoc_last]

theorem middle (a N t : ℝ≥0) (i : Fin (n+1)) :
    times a N t n i.succ.castSucc = a + i.val*t := by
  rw [Fin.castSucc_succ,times,Fin.cons_succ,Fin.snoc_castSucc]

theorem first (a N t : ℝ≥0) (n : ℕ) :
    times a N t n (0 : Fin (n+2)).succ = a := by
  simpa using middle a N t (0 : Fin (n+1))

theorem last (a N t : ℝ≥0) (n : ℕ) :
    times a N t n (Fin.last (n+1)).castSucc = a+n*t := by
  rw [← Fin.succ_last,middle,Fin.val_last]

theorem advance (a N t : ℝ≥0) (i : Fin n) :
    times a N t n i.castSucc.succ.succ = times a N t n i.castSucc.succ.castSucc + t := by
  rw [middle,← Fin.castSucc_succ,← Fin.castSucc_succ,middle]
  simp [add_mul,add_assoc]

theorem duration (a N t : ℝ≥0) : ∀ i ∈ core n, spans (times a N t n) i = t := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
  obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hj
  change times a N t n k.castSucc.succ.succ - times a N t n k.castSucc.succ.castSucc = _
  rw [advance,add_tsub_cancel_left]

theorem strict (ha : 0 < a) (ht : 0 < t) (hb : a+n*t < N) : StrictMono (times a N t n) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  cases i using Fin.cases with
  | zero => rwa [Fin.castSucc_zero,start,first]
  | succ i =>
    cases i using Fin.lastCases with
    | last => rwa [Fin.succ_last,Fin.succ_last,last,finish]
    | cast j => rw [advance]; exact lt_add_of_pos_right _ ht

theorem front (B : Box) (ξ : Timeline) (a N t : ℝ≥0) (n : ℕ) :
    pieces (times a N t n) B ξ 0 = ξ (0,a) B := by
  rw [pieces,Fin.castSucc_zero,start,first,NNReal.coe_zero]

theorem back (B : Box) (ξ : Timeline) (a N t : ℝ≥0) (n : ℕ) :
    pieces (times a N t n) B ξ (Fin.last (n+1)) = ξ (↑(a+n*t),N) B := by
  rw [pieces,last,Fin.succ_last,finish]

def center {α : Type} (w : Fin (n+2) → List α) : Fin n → List α :=
  fun i => w i.castSucc.succ

theorem center_pieces (hv : StrictMono (times a N t n)) :
    ∀ᵐ ξ ∂process, ∀ B, joined (center (pieces (times a N t n) B ξ)) = ξ (a,↑(a+n*t)) B := by
  let v := fun i : Fin (n+1) => times a N t n i.succ.castSucc
  have hv' : StrictMono v := fun _ _ h => hv
    (Fin.castSucc_lt_castSucc_iff.mpr (Fin.succ_lt_succ_iff.mpr h))
  have h₀ : v 0 = a := by unfold v; rw [middle]; simp
  have h₁ : v (Fin.last n) = a+n*t := by unfold v; rw [middle,Fin.val_last]
  filter_upwards [pieces_joined hv' h₀ h₁] with ξ h B
  refine Eq.trans (congrArg joined ?_) (h B)
  funext i
  simp only [center,pieces,v,Fin.castSucc_succ]

end Late

end Response

end
end KPZ
