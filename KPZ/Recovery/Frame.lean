module

public import KPZ.Recovery.Tracking
public import KPZ.Road.Floor

@[expose] public section

namespace KPZ.Recovery

open MeasureTheory Set Filter Penalty Road Local Junction Tests Realize
open scoped Classical
noncomputable section

variable {c : Setup} {M n T j P Λ : ℕ} {s u w ξ δ z D : ℝ}

theorem rescale (h : Admissible M n w) (ht : 0 < T) (hz : 0 < z) (hz' : z ≤ 1)
    (he : z*T = j) :
    Admissible M (T*n) (z*w) := by
  obtain ⟨x,hx,hx'⟩ := h.space
  refine ⟨Nat.mul_pos ht h.length,mul_pos hz h.positive,
    (mul_le_of_le_one_left h.positive.le hz').trans h.upper,
    dvd_mul_of_dvd_right h.time T,j*x,dvd_mul_of_dvd_right hx j,?_⟩
  rw [Nat.cast_mul,hx',← he,Nat.cast_mul]
  ring

theorem lengths (hs : Parameters s M) (h : Admissible M n w)
    (h' : Admissible M (T*n) (z*w)) (Λ : ℕ) :
    (frame Λ s (T*n) (z*w)).layers = T * (frame Λ s n w).layers := by
  rw [← Nat.cast_inj (R := ℝ),frame_layers Λ hs h',Nat.cast_mul,Nat.cast_mul,frame_layers Λ hs h]
  ring

theorem widths (hs : Parameters s M) (h : Admissible M n w)
    (h' : Admissible M (T*n) (z*w)) (Λ : ℕ) (he : z*T = j) :
    (frame Λ s (T*n) (z*w)).drift = (j:ℤ) * (frame Λ s n w).drift := by
  rw [← Int.cast_inj (α := ℝ),Int.cast_mul,Int.cast_natCast,← he,frame_drift Λ hs h',
    frame_drift Λ hs h,Nat.cast_mul]
  ring

theorem slope (hs : Parameters s M) (h : Admissible M n w)
    (hf : c.f = frame c.Λ s n w) (T : ℕ) (z : ℝ) :
    (frame c.Λ s (T*n) (z*w)).slope*c.f.layers = z*c.f.drift := by
  rw [hf,← frame_winds c.valid hs h]
  simp only [frame]
  ring

theorem size_bounds (hs : Parameters s M) (h : Admissible M n w) (Λ : ℕ) :
    let f := frame Λ s n w
    (f.layers:ℝ) ≤ 2*f.time ∧ |(f.drift:ℝ)| ≤ f.space ∧ f.radius ≤ f.space := by
  have hu : 0 ≤ (n:ℝ)*w := mul_nonneg (by positivity) h.positive.le
  have h₁ : 1+s ≤ 2 := by linarith [hs.small]
  have h₂ : 0 ≤ 1-s := by linarith [hs.small]
  dsimp only
  rw [frame_layers Λ hs h,frame_drift Λ hs h,abs_of_nonneg (mul_nonneg hu h₂)]
  simp only [frame]
  refine ⟨?_,mul_le_of_le_one_right hu (by linarith [hs.positive]),?_⟩
  · linarith only [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (n:ℝ)*Λ^10 by positivity)]
  rw [mul_div_assoc]
  exact mul_le_of_le_one_right hu (by linarith [hs.small])

theorem clearance (hs : Parameters s M) (h : Admissible M n w)
    (hf : c.f = frame c.Λ s n w) (he : z*T = j) :
    (s*j/1000)*c.f.drift ≤ (frame c.Λ s (T*n) (z*w)).radius := by
  rw [hf,frame_drift _ hs h]
  have hh := (size_bounds hs h c.Λ).2.1
  rw [frame_drift _ hs h] at hh
  have hp := hs.positive
  apply (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hh)
    (show 0 ≤ s*j/1000 by positivity)).trans_eq
  rw [← he]
  simp only [frame,Nat.cast_mul]
  ring

end
end KPZ.Recovery
