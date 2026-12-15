module

public import KPZ.NestTests.Basic
public import KPZ.Response.ProbeGrid

@[expose] public section

namespace KPZ.Response.Coordinates.Nest

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

namespace Panels

def indices (h : ℝ) := window 0 ⌈5/h⌉₊

def start (s : ℝ) (z : Tile) (i : ℤ) : ℝ := z.1 + i*s

def finish (s : ℝ) (z : Tile) (i : ℤ) : ℝ := start s z i + s

variable {r h s a b t : ℝ} {z : Tile}

theorem integer (hs : ∃ k : ℤ, s = k) (z : Tile) (i : ℤ) :
    (∃ k : ℤ, start s z i = k) ∧ (∃ k : ℤ, finish s z i = k) := by
  obtain ⟨k, rfl⟩ := hs
  exact ⟨⟨z.1+i*k, by simp [start]⟩, ⟨z.1+i*k+k, by simp [finish,start]⟩⟩

theorem inside (hr : 0 < r) (hh : 0 < h) (hh' : h ≤ 1/1000) (hs : s = h*r)
    (z : Tile) {i : ℤ} (hi : i ∈ indices h) :
    z.1-6*r ≤ start s z i ∧ finish s z i ≤ z.1+6*r := by
  have h₀ : 0 < s := hs.symm ▸ mul_pos hh hr
  have hi' := Ramp.window_iff.mp hi
  rw [Int.cast_zero, sub_zero] at hi'
  have h₁ := (mul_le_mul_of_nonneg_right (hi'.trans
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ 5/h)).le) h₀.le)
  rw [add_mul, one_mul, show (5/h)*s = 5*r by rw [hs]; field_simp] at h₁
  have h₂ := abs_le.mp (show |i*s| ≤ 5*r + s by
    rwa [abs_mul,abs_of_pos h₀])
  have h₃ : s ≤ r/1000 := by rw [hs]; linarith [mul_le_mul_of_nonneg_right hh' hr.le]
  unfold finish start
  constructor <;> linarith

theorem cover (hr : 0 < r) (hh : 0 < h) (hs : s = h*r)
    (ha : z.1-5*r ≤ a) (hb : b ≤ z.1+5*r) (hab : 2*s ≤ b-a) :
    ∃ i ∈ indices h, a ≤ start s z i ∧ finish s z i ≤ b := by
  have h₀ : 0 < s := hs.symm ▸ mul_pos hh hr
  let i := ⌈(a-z.1)/s⌉
  have h₁ := (div_le_iff₀ h₀).mp (Int.le_ceil ((a-z.1)/s))
  have h₂ := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one ((a-z.1)/s)) h₀
  rw [add_mul, div_mul_cancel₀ _ h₀.ne', one_mul] at h₂
  have hl : a ≤ start s z i := by unfold start i; linarith
  have hu : finish s z i ≤ b := by unfold finish start i; linarith
  refine ⟨i, Band.mem_window_of_real (le_trans ?_ (Nat.le_ceil _)), hl, hu⟩
  rw [Int.cast_zero, sub_zero]
  apply le_of_mul_le_mul_right _ h₀
  rw [← abs_of_pos h₀, ← abs_mul, abs_of_pos h₀, show 5/h*s = 5*r by rw [hs]; field_simp]
  unfold finish start at hu
  unfold start at hl
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem separated (hr : 0 < r) (hh : 0 < h) (hh' : h ≤ 1/1000) (hs : s = h*r)
    (ht : |(z.1:ℝ)-t| ≤ r/8) (ha : t-4*r ≤ a) (hab : r/16 ≤ b-a) (hb : b ≤ t+4*r) :
    ∃ i ∈ indices h, a ≤ start s z i ∧ finish s z i ≤ b ∧
      (finish s z i ≤ t-s ∨ t+s ≤ start s z i) := by
  have h₀ : s ≤ r/1000 := by rw [hs]; linarith [mul_le_mul_of_nonneg_right hh' hr.le]
  have h₁ := abs_le.mp ht
  have hl : z.1-5*r ≤ a := by linarith
  have hu : b ≤ z.1+5*r := by linarith
  rcases le_total (a+2*s) (t-s) with h|h
  · obtain ⟨i,hi,hp,hq⟩ := cover hr hh hs hl (by linarith : a+2*s ≤ z.1+5*r) (by linarith)
    exact ⟨i,hi,hp,by linarith,.inl (hq.trans h)⟩
  obtain ⟨i,hi,hp,hq⟩ := cover hr hh hs (by linarith : z.1-5*r ≤ b-2*s) hu (by linarith)
  exact ⟨i,hi,by linarith,hq,.inr (by linarith)⟩

end Panels

end
end KPZ.Response.Coordinates.Nest
