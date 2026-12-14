module

public import KPZ.Lattice.Tour

@[expose] public section

namespace KPZ.Comparison

open Penalty
noncomputable section

abbrev Corner := ℝ × ℝ

def embed (z : Point) : Corner := (z.1,z.2)

def Inside (a b : Corner) (z : Point) :=
  a.1 < (z.1:ℝ) ∧ (z.1:ℝ) < b.1 ∧ a.2 < (z.2:ℝ) ∧ (z.2:ℝ) < b.2

def merit (h d : ℝ) := h - 4*(d-h)^2/h

def shape (a b : Corner) := merit (b.1-a.1) (b.2-a.2)

def center (a b : Corner) : Corner := ((a.1+b.1)/2,(a.2+b.2)/2)

theorem shape_halves (a b : Corner) :
    shape a (center a b) + shape (center a b) b = shape a b := by
  have hm (h d : ℝ) : merit (h/2) (d/2) = merit h d / 2 := by
    unfold merit
    rw [div_div_eq_mul_div]
    ring
  have he (x y : ℝ) : (x+y)/2-x = (y-x)/2 := by ring
  have hf (x y : ℝ) : y-(x+y)/2 = (y-x)/2 := by ring
  simp only [shape,center,he,hf,hm,add_halves]

variable {h d x y s : ℝ}

theorem merit_le (hh : 0 < h) (d : ℝ) : merit h d ≤ h :=
  sub_le_self _ (by positivity)

theorem merit_slope (hh : 0 < h) (hd : 0 < merit h d) :
    1/2 < d/h ∧ d/h < 3/2 := by
  have he := (div_lt_iff₀ hh).mp (sub_pos.mp hd)
  constructor
  · rw [lt_div_iff₀ hh]
    nlinarith
  rw [div_lt_iff₀ hh]
  nlinarith

theorem merit_split (hx : 0 < x) (hxh : x < h) (d y : ℝ) :
    merit x y + merit (h-x) (d-y) =
      merit h d - (4*(y-(d/h)*x)^2/x + 4*(y-(d/h)*x)^2/(h-x)) := by
  have hh := hx.trans hxh
  have hu := sub_pos.mpr hxh
  unfold merit
  field_simp
  ring

theorem split_error {u : ℝ} (hh : 0 < h) (hu : h/4 ≤ u)
    (hy : 0 ≤ y) (he : y ≤ s*h/16) :
    4*y^2/u ≤ s^2*h/16 := by
  have hp : 0 < u := by linarith
  rw [div_le_iff₀ hp]
  apply le_trans _ (mul_le_mul_of_nonneg_left hu (by positivity))
  have ht := pow_le_pow_left₀ hy he 2
  linarith only [ht]

theorem segment_split (hh : 0 < h) (hd : 0 < merit h d) (hs : s ≤ 1)
    (hl : h/4 ≤ x) (hr : x ≤ h-h/4)
    (hy : d/h*x ≤ y) (hu : y ≤ d/h*x+s*h/16) :
    0 < x ∧ x < h ∧ 0 < y ∧ y < d ∧
      merit h d - s^2*h/8 ≤ merit x y + merit (h-x) (d-y) := by
  have hx : 0 < x := by linarith
  have hxh : x < h := by linarith
  have hv := (merit_slope hh hd).1
  have hy₁ : 0 < y := (mul_pos (by linarith : 0 < d/h) hx).trans_le hy
  have hy₂ : y < d := by
    have h₁ := mul_lt_mul_of_pos_right hv (sub_pos.mpr hxh)
    rw [mul_sub (d/h),div_mul_cancel₀ _ hh.ne'] at h₁
    linarith [mul_le_mul_of_nonneg_right hs hh.le]
  refine ⟨hx,hxh,hy₁,hy₂,?_⟩
  rw [merit_split hx hxh]
  have h₁ := sub_nonneg.mpr hy
  have h₂ : y-d/h*x ≤ s*h/16 := by linarith
  linarith only [split_error hh hl h₁ h₂,split_error hh (by linarith : h/4 ≤ h-x) h₁ h₂]

end
end KPZ.Comparison
