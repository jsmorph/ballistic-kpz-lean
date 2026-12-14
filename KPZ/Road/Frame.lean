module

public import KPZ.Road.Inputs

@[expose] public section

namespace KPZ.Road

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty

/-- Time is in layers and position is in sites. -/
structure Frame where
  layers : ℕ
  drift : ℤ
  slope : ℝ
  radius : ℝ
  time : ℝ
  space : ℝ

def Frame.period (f : Frame) : Point := (f.layers,f.drift)

def Frame.flip (f : Frame) : Frame := { f with drift := -f.drift, slope := -f.slope }

def Frame.mul (f : Frame) (k : ℕ) : Frame where
  layers := k*f.layers
  drift := k*f.drift
  slope := f.slope
  radius := k*f.radius
  time := k*f.time
  space := k*f.space

def frame (Λ : ℕ) (s : ℝ) (n : ℕ) (w : ℝ) : Frame where
  layers := ⌊(n:ℝ)*(1+s)*Λ^10⌋₊
  drift := ⌊(n:ℝ)*w*(1-s)⌋
  slope := w * (1-s) / (1+s) * (tau Λ:ℝ)
  radius := n*w*s/1000
  time := n*(Λ:ℝ)^10
  space := n*w

variable {Λ M n k : ℕ} {s w : ℝ}

@[simp] theorem Frame.flip_flip (f : Frame) : f.flip.flip = f := by simp [flip]

theorem Frame.flip_mul (f : Frame) (k : ℕ) : (f.mul k).flip = f.flip.mul k := by
  simp [flip,mul]

theorem Frame.flip_period (f : Frame) : f.flip.period = mirror f.period := rfl

theorem Frame.mul_period (f : Frame) (k : ℕ) : (f.mul k).period = k • f.period := by
  ext <;> simp [period,mul]

theorem frame_layers (Λ : ℕ) (hs : Parameters s M) (h : Admissible M n w) :
    ((frame Λ s n w).layers:ℝ) = n*(1+s)*(Λ:ℝ)^10 := by
  obtain ⟨r,hr⟩ := hs.divisible h.time
  have he : (↑((n+r)*Λ^10):ℝ) = n*(1+s)*(Λ:ℝ)^10 := by
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,hr]
    ring
  simp only [frame,← he,Nat.floor_natCast]

theorem frame_drift (Λ : ℕ) (hs : Parameters s M) (h : Admissible M n w) :
    ((frame Λ s n w).drift:ℝ) = n*w*(1-s) := by
  obtain ⟨x,hx,he⟩ := h.space
  obtain ⟨r,hr⟩ := hs.divisible hx
  have he' : ((x-(r:ℤ):ℤ):ℝ) = n*w*(1-s) := by
    rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,hr,he]
    ring
  simp only [frame,← he',Int.floor_intCast]

theorem frame_layers_pos (hΛ : 0 < Λ) (hs : Parameters s M) (h : Admissible M n w) :
    0 < (frame Λ s n w).layers := by
  rw [← Nat.cast_pos (α := ℝ),frame_layers Λ hs h]
  have := h.length
  have := hs.positive
  positivity

theorem frame_duration (hΛ : 0 < Λ) (hs : Parameters s M) (h : Admissible M n w) :
    (frame Λ s n w).layers * (tau Λ:ℝ) = n*(1+s) := by
  rw [frame_layers Λ hs h,mul_assoc,mul_comm _ (tau Λ:ℝ),tau_mul hΛ,mul_one]

theorem frame_winds (hΛ : 0 < Λ) (hs : Parameters s M) (h : Admissible M n w) :
    (frame Λ s n w).slope * (frame Λ s n w).layers = (frame Λ s n w).drift := by
  rw [frame_drift Λ hs h]
  change w * (1-s) / (1+s) * (tau Λ:ℝ) * _ = _
  rw [mul_assoc,mul_comm (tau Λ:ℝ),frame_duration hΛ hs h]
  have := hs.positive
  field_simp

theorem frame_speed (hΛ : 0 < Λ) (hs : Parameters s M) (h : Admissible M n w) :
    |(frame Λ s n w).slope| ≤ 1 := by
  have hw := h.positive
  have hp := hs.positive
  have hq : 0 < 1-s := by linarith [hs.small]
  have ht := tau_real_pos hΛ
  have hτ : (tau Λ:ℝ) ≤ 1 := by
    rw [tau_real]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hΛ))
  change |w * (1-s) / (1+s) * (tau Λ:ℝ)| ≤ 1
  rw [abs_of_pos (by positivity)]
  apply le_trans (mul_le_of_le_one_right (by positivity) hτ)
  rw [div_le_iff₀ (by positivity),one_mul]
  nlinarith [h.upper]

theorem frame_mul (Λ : ℕ) (hs : Parameters s M) (h : Admissible M n w) (hk : 0 < k) :
    frame Λ s (k*n) w = (frame Λ s n w).mul k := by
  have he : (frame Λ s (k*n) w).layers = k * (frame Λ s n w).layers := by
    rw [← Nat.cast_inj (R := ℝ),frame_layers Λ hs (h.mul hk),Nat.cast_mul,Nat.cast_mul,
      frame_layers Λ hs h]
    ring
  have hd : (frame Λ s (k*n) w).drift = k * (frame Λ s n w).drift := by
    rw [← Int.cast_inj (α := ℝ),frame_drift Λ hs (h.mul hk),Int.cast_mul,Int.cast_natCast,
      frame_drift Λ hs h,Nat.cast_mul]
    ring
  simp only [frame,Frame.mul,Nat.cast_mul,Frame.mk.injEq] at he hd ⊢
  exact ⟨he,hd,trivial,by ring,by ring,by ring⟩

end
end KPZ.Road
