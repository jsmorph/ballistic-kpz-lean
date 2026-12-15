module

public import KPZ.Response.EligibleScores
public import KPZ.Response.FreshEstimate

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals Calibration Fields Diameter

namespace Meeting

open Exposure

variable {n : ℕ} {t N : ℝ≥0} {D A E z : ℝ}

def dates (N t : ℝ≥0) (n : ℕ) : Fin (n+2) → ℝ≥0 :=
  Fin.snoc (fun i => N/3 + (i.val:ℝ≥0)*t) N

def panels (n : ℕ) : Finset (Fin (n+1)) := Finset.univ.map Fin.castSuccEmb

theorem panels_card (n : ℕ) : (panels n).card = n := by simp [panels]

theorem date_end (N t : ℝ≥0) (n : ℕ) : dates N t n (Fin.last (n+1)) = N :=
  Fin.snoc_last _ _

theorem date (N t : ℝ≥0) (i : Fin (n+1)) :
    dates N t n i.castSucc = N/3 + (i.val:ℝ≥0)*t :=
  Fin.snoc_castSucc _ _ _

theorem date_start (N t : ℝ≥0) (n : ℕ) : dates N t n 0 = N/3 := by
  simpa using date N t (0 : Fin (n+1))

theorem date_advance (N t : ℝ≥0) (i : Fin n) :
    dates N t n i.castSucc.succ = dates N t n i.castSucc.castSucc + t := by
  rw [← Fin.castSucc_succ,date,date,Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one]
  ring

theorem span_eq (N t : ℝ≥0) : ∀ i ∈ panels n, spans (dates N t n) i = t := by
  intro i hi
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
  change dates N t n j.castSucc.succ - dates N t n j.castSucc.castSucc = _
  rw [date_advance,add_tsub_cancel_left]

theorem interior (h : (n:ℝ≥0)*t = N/3) (i : Fin (n+1)) :
    (N:ℝ)/3 ≤ dates N t n i.castSucc ∧ (dates N t n i.castSucc:ℝ) ≤ 2*N/3 := by
  have hi : (i.val:ℝ≥0)*t ≤ N/3 := h ▸ mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Fin.le_last i)) (by positivity : 0 ≤ t)
  rw [date]
  have hh := NNReal.coe_le_coe.mpr hi
  push_cast at hh ⊢
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · linarith only [hh]

theorem dates_mono (h : (n:ℝ≥0)*t = N/3) (ht : 0 < t) (hN : 0 < N) :
    StrictMono (dates N t n) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  cases i using Fin.lastCases with
  | last =>
    rw [Fin.succ_last,date_end]
    exact NNReal.coe_lt_coe.mp (lt_of_le_of_lt (interior h _).2
      (by linarith only [NNReal.coe_pos.mpr hN]))
  | cast j =>
    rw [date_advance]
    exact lt_add_of_pos_right _ ht

def sites (D : ℝ) (x : ℤ) (w : Itinerary n) (i : Fin n) : Box :=
  window (site x w i) ⌊D/2⌋₊

theorem narrow_sites (hD : 0 ≤ D) (x : ℤ) (w : Itinerary n) (i : Fin n) :
    Narrow (sites D x w i) D := by
  intro a ha b hb
  have hs (a : ℤ) (ha : a ∈ sites D x w i) : |(a:ℝ)-site x w i| ≤ D/2 := by
    rw [← Int.cast_sub,← cast_abs_int]
    exact (Nat.cast_le.mpr (mem_window.mp ha)).trans (Nat.floor_le (by positivity))
  linarith only [hs a ha,hs b hb,abs_sub_le (a:ℝ) (site x w i) b,
    abs_sub_comm (site x w i:ℝ) b]

theorem near_sites {x y : ℤ} {w u : Itinerary n} {i : Fin n}
    (h : |(site x w i:ℝ)-site y u i| ≤ D/2) : site y u i ∈ sites D x w i := by
  apply mem_window.mpr
  rw [abs_sub_comm,← Int.cast_sub,← cast_abs_int] at h
  exact Nat.le_floor h

theorem required_score {B : Box} {ξ : Timeline} {x : ℤ} {w : Itinerary (n+1)}
    (hz : 0 < z) (ha : Scores (N/3) N A E ξ) (hb : Scores (N/3+n*t) N A E ξ)
    (hd : ∀ y, FiniteDepth (ξ (↑(N/3+n*t),N)) y)
    (hx : Eligible (N/3) N A x ξ) (hw : Follows x w (pieces (dates N t n) B ξ))
    (he : score (joined w) = seed x (ξ (↑(N/3),N)))
    (hs : ∀ i, Eligible (dates N t n i.castSucc) N A (site x w i) ξ) :
    -(z*(2*E)) ≤ ∑ i ∈ panels n, z * ((score (w i) : ℝ)-speed*t) := by
  let i := Fin.last n
  have h₁ := (abs_le.mp (ha x hx).2).1
  have h₂ := hs i
  have h₃ := hw i
  rw [date] at h₂
  rw [pieces,date,Fin.succ_last,date_end] at h₃
  have h₄ := (abs_le.mp (hb _ h₂).2).2
  have h₅ := Nat.cast_le (α := ℝ) |>.mpr (h₃.le_best.trans ((hd _).le_seed B))
  rw [← he,Ramp.cuts_score,Fin.sum_univ_castSucc] at h₁
  rw [← Finset.mul_sum,← mul_neg,Finset.sum_sub_distrib,Finset.sum_const,
    panels_card,nsmul_eq_mul,panels,Finset.sum_map]
  push_cast at h₁ h₄ h₅
  apply mul_le_mul_of_nonneg_left _ hz.le
  change _ ≤ ∑ j : Fin n, (score (w j.castSucc):ℝ) - n*(speed*t)
  unfold i at h₄ h₅
  linarith only [h₁,h₄,h₅]

end Meeting

end Response

end
end KPZ
