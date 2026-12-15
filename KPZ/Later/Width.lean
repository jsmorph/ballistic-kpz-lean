module

public import KPZ.Later.Cost

@[expose] public section

namespace KPZ.Later

open MeasureTheory Set Filter Penalty Road Local Junction
open scoped Classical
noncomputable section

variable {d c : Setup} {i j k t : ℤ} {ω : Inputs} {n m : ℕ}
open Access
variable {H : ℤ} {g T : ℕ}
variable {a b B Q R D : ℕ} {C L s : ℝ}

def width (c d : Setup) : ℝ := d.f.drift / (c.f.drift:ℝ)

theorem width_mul (c d : Setup) : width c d * c.f.drift = d.f.drift :=
  div_mul_cancel₀ _ (Int.cast_pos.mpr c.drift).ne'

structure Compatible (c d : Setup) (C : ℝ) : Prop where
  mesh : d.Λ = c.Λ
  nonneg : 0 ≤ C
  cheap : d.β/c.β ≤ C
  wide : 1 ≤ width c d
  ratio : width c d * c.f.layers ≤ C*d.f.layers

theorem tile_bound (h : 1 ≤ width c d) (ω : Inputs) (t : ℤ) :
    |((Panels.tileAt c ((path d).site ω) t).2:ℝ)| ≤ 6*width c d := by
  let x := (path d).site ω t
  have h₀ := (Int.ediv_eq_iff_of_pos c.drift).mp (rfl : x/c.f.drift = x/c.f.drift)
  have h₁ := abs_le.mp (confined d ω t)
  have hm : |x/c.f.drift*c.f.drift| ≤ 5*d.f.drift+c.f.drift := by
    change -(5*d.f.drift) ≤ x ∧ x ≤ 5*d.f.drift at h₁
    rw [abs_le]
    have := c.drift
    omega
  have hm' : |((x/c.f.drift:ℤ):ℝ)*(c.f.drift:ℝ)| ≤ 5*d.f.drift+c.f.drift := by
    exact_mod_cast hm
  have hc : 0 < (c.f.drift:ℝ) := Int.cast_pos.mpr c.drift
  rw [abs_mul,abs_of_pos hc] at hm'
  change |((x/c.f.drift:ℤ):ℝ)| ≤ _
  apply le_of_mul_le_mul_right _ hc
  linarith only [hm',width_mul c d,mul_le_mul_of_nonneg_right h hc.le]

theorem bin_bound (h : 1 ≤ width c d) (hB : 0 < B) (ω : Inputs) (i : ℕ) :
    |(bin c ((path d).site ω) B i:ℝ)| * B ≤ 6*width c d+B := by
  have ha := tile_bound h ω (Panels.layer c i)
  rw [Panels.tile_sample,Panels.sample] at ha
  have hb := (rounding hB c ((path d).site ω) i).2
  have hb' := (rounding hB c ((path d).site ω) i).1
  have hu : |Panels.atRow c ((path d).site ω) i -
      bin c ((path d).site ω) B i * B| ≤ (B:ℤ) := by rw [abs_of_nonneg hb']; exact hb.le
  have hu' : |(Panels.atRow c ((path d).site ω) i:ℝ) -
      bin c ((path d).site ω) B i * B| ≤ B := by exact_mod_cast hu
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) B),← abs_mul,abs_le]
  rw [abs_le] at hu' ha
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  constructor <;> linarith

def block (c d : Setup) (T : ℕ) := d.f.layers / (T*c.f.layers)+1

theorem block_pos (c d : Setup) (T : ℕ) : 0 < block c d T := Nat.succ_pos _

theorem block_bounds (h : Compatible c d C) (ht : 0 < T) (hu : (T:ℝ) ≤ s*width c d) :
    width c d ≤ C * block c d T * T ∧
    (block c d T:ℝ) * T * c.f.layers ≤ (1+s*C)*d.f.layers := by
  have hc : (0:ℝ) < c.f.layers := Nat.cast_pos.mpr c.layers
  have h₁ : d.f.layers ≤ T*c.f.layers * block c d T :=
    (Nat.lt_mul_div_succ d.f.layers (Nat.mul_pos ht c.layers)).le
  have h₂ : T*c.f.layers*block c d T ≤ d.f.layers + T*c.f.layers := by
    rw [block,mul_add,mul_one]
    exact add_le_add_left (Nat.mul_div_le _ _) _
  have h₁' : (d.f.layers:ℝ) ≤ T*c.f.layers * (block c d T:ℝ) := by exact_mod_cast h₁
  have h₂' : (T:ℝ)*c.f.layers*block c d T ≤ d.f.layers + T*(c.f.layers:ℝ) := by exact_mod_cast h₂
  have hs : 0 < s := pos_of_mul_pos_left ((Nat.cast_pos.mpr ht).trans_le hu)
    (zero_le_one.trans h.wide)
  constructor
  · apply le_of_mul_le_mul_right _ hc
    exact h.ratio.trans ((mul_le_mul_of_nonneg_left h₁' h.nonneg).trans_eq (by ring))
  linarith only [h₂',mul_le_mul_of_nonneg_right hu hc.le,mul_le_mul_of_nonneg_left h.ratio hs.le]

end
end KPZ.Later
