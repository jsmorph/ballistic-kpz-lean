module

public import KPZ.Response.ShellZones
public import KPZ.Response.GeometryLocal

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

open KPZ.Response.Trials

namespace Shell

open Calibration Fields Comparison.Endpoint Comparison.Shape Annulus Geometry
open Band

variable {s t x y : ℝ}

theorem price_time (hs : 0 ≤ s) (hst : s ≤ t) (x : ℝ) :
    bill (1/2) s x ≤ bill (1/2) t x + incline (1/2)*(t-s) := by
  rcases eq_or_lt_of_le hs with rfl|hs
  · have h := add_nonneg (cone_half.bill_nonneg hst x)
      (mul_nonneg cone_half.incline_nonneg (sub_nonneg.mpr hst))
    simpa [bill] using h
  obtain ⟨p,hp,h⟩ := cone_half.bill_line hs x
  have hd := dual_lipschitz p 0
  rw [dual_zero,sub_zero] at hd
  have h₁ := cone_half.bill_support hp (hs.trans_le hst) x
  linarith only [h,h₁,mul_le_mul_of_nonneg_right (le_trans (abs_le.mp hd).2 hp)
    (sub_nonneg.mpr hst)]

theorem price_unit (hs : 0 ≤ s) (h : |x-y| ≤ 1) :
    bill (1/2) s x ≤ bill (1/2) s y + incline (1/2) := by
  rcases eq_or_lt_of_le hs with rfl|hs
  · simpa [bill] using cone_half.incline_nonneg
  obtain ⟨p,hp,he⟩ := cone_half.bill_line hs x
  have h₁ := cone_half.bill_support hp hs y
  have h₂ : p*(x-y) ≤ incline (1/2) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans (by rwa [mul_one])
  linarith only [he,h₁,h₂]

theorem price_split (x : ℝ) :
    bill (1/2) s (s*x) + bill (1/2) t (t*x) = bill (1/2) (s+t) ((s+t)*x) := by
  have he (a : ℝ) : bill (1/2) a (a*x) = a * continued (1/2) x := by
    by_cases ha : a = 0
    · simp [ha,bill]
    rw [bill,mul_div_cancel_left₀ _ ha]
  rw [he,he,he,add_mul]

variable {i j : ℤ} {n m : ℕ} {R : ℝ}

theorem floor_gap (x : ℝ) (h : |x-i| ≤ n) : |(⌊x⌋:ℝ)-i| ≤ n := by
  rw [abs_le] at h ⊢
  refine ⟨?_,by linarith only [Int.floor_le x,h.2]⟩
  have hl : i-(n:ℤ) ≤ ⌊x⌋ := Int.le_floor.mpr (by push_cast; linarith only [h.1])
  exact neg_le_sub_iff_le_add.mpr (by
    have : ((i-(n:ℤ):ℤ):ℝ) ≤ ⌊x⌋ := by exact_mod_cast hl
    push_cast at this
    linarith only [this])

theorem interpolate (hi : |(i:ℝ)| ≤ R) (hj : |(j:ℝ)| ≤ R)
    (h : |(j:ℝ)-i| ≤ (n:ℝ)+m) :
    ∃ z : ℤ, |(z:ℝ)| ≤ R ∧ |(z:ℝ)-i| ≤ n ∧ |(j:ℝ)-z| ≤ m ∧
      bill (1/2) (2*n) ((z:ℝ)-i) + bill (1/2) (2*m) ((j:ℝ)-z) ≤
        bill (1/2) (2*(n+m:ℕ)) ((j:ℝ)-i) + 2*incline (1/2) := by
  let s : ℝ := 2*n
  let t : ℝ := 2*m
  let v := ((j:ℝ)-i)/(s+t)
  have hs : 0 ≤ s := by unfold s; positivity
  have ht : 0 ≤ t := by unfold t; positivity
  have he : (s+t)*v = (j:ℝ)-i := by
    rcases eq_or_lt_of_le (add_nonneg hs ht) with h₀|h₀
    · unfold s t at h₀
      rw [← h₀,zero_mul]
      linarith only [h₀,abs_le.mp h]
    exact mul_div_cancel₀ _ h₀.ne'
  have hv : |v| ≤ 1/2 := by
    rcases eq_or_lt_of_le (add_nonneg hs ht) with h₀|h₀
    · simp [v,← h₀]
    unfold v
    rw [abs_div,abs_of_pos h₀,div_le_iff₀ h₀]
    unfold s t
    linarith only [h]
  let X := (i:ℝ)+s*v
  have hX : X = (j:ℝ)-t*v := by unfold X; linarith only [he]
  have h₁ : |X-i| ≤ n := by
    rw [show X-i = s*v by unfold X; ring,abs_mul,abs_of_nonneg hs]
    exact (mul_le_mul_of_nonneg_left hv hs).trans_eq (by unfold s; ring)
  have h₂ : |X-j| ≤ m := by
    rw [hX,sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul,abs_of_nonneg ht]
    exact (mul_le_mul_of_nonneg_left hv ht).trans_eq (by unfold t; ring)
  refine ⟨⌊X⌋,?_,floor_gap X h₁,by rw [abs_sub_comm]; exact floor_gap X h₂,?_⟩
  · rw [abs_le] at hi hj ⊢
    rcases le_total 0 v with hv|hv
    · have h₃ : i ≤ ⌊X⌋ := Int.le_floor.mpr (le_add_of_nonneg_right (mul_nonneg hs hv))
      exact ⟨hi.1.trans (by exact_mod_cast h₃),(Int.floor_le X).trans
        (hX.le.trans ((sub_le_self _ (mul_nonneg ht hv)).trans hj.2))⟩
    have h₃ : j ≤ ⌊X⌋ := Int.le_floor.mpr
      (by linarith only [hX,mul_nonpos_of_nonneg_of_nonpos ht hv])
    exact ⟨hj.1.trans (by exact_mod_cast h₃),(Int.floor_le X).trans
      ((add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hs hv)).trans hi.2)⟩
  have h₃ : |((⌊X⌋:ℝ)-i)-s*v| ≤ 1 := by
    rw [sub_sub,show (i:ℝ)+s*v = X from rfl,abs_le]
    constructor <;> linarith only [Int.lt_floor_add_one X,Int.floor_le X]
  have h₄ : |((j:ℝ)-⌊X⌋)-t*v| ≤ 1 := by
    rw [sub_right_comm,← hX,abs_le]
    constructor <;> linarith only [Int.lt_floor_add_one X,Int.floor_le X]
  rw [show (2:ℝ)*(n+m:ℕ) = s+t by unfold s t; push_cast; ring]
  linarith only [price_unit hs h₃,price_unit ht h₄,
    show bill (1/2) s (s*v) + bill (1/2) t (t*v) = bill (1/2) (s+t) ((j:ℝ)-i) by
      rw [price_split,he]]

end Shell

end Coordinates

end Response

end
end KPZ
