module

public import KPZ.Sharp.Shift

@[expose] public section

namespace KPZ.Sharp

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Tests Hull Panels Lower

def normal (c : Setup) (s : Bool) (v : Vertex) := if s then along c v else across c v

def origin (p : Point) : Vertex := .site p.1 p.2

variable {g : Grid} {c : Setup} {X : ℤ → ℤ} {s : Bool} {p : Point} {a b i j t x : ℤ}
  {ω : Inputs} {v : Vertex}

theorem normal_mid (c : Setup) (s : Bool) (t x : ℤ) :
    2*normal c s (.mid t x) =
      normal c s (.site t x)+normal c s (.site (t+1) (x+1)) ∧
    2*normal c s (.mid t x) =
      normal c s (.site t (x+1))+normal c s (.site (t+1) x) := by
  cases s <;> simp only [normal,Bool.false_eq_true,ite_false,ite_true,along,across,
    time,space,Vertex.height,Vertex.position] <;> push_cast <;> constructor <;> ring

theorem FrameAt.radius_le (h : FrameAt g c) :
    c.f.radius ≤ g.s/500*c.f.drift := by
  rw [h.radius,h.space]
  have hp : 0 < c.f.space := pos_of_mul_pos_left
    (h.space ▸ c.scale.drift_real : 0 < c.f.space*(1-g.s)) g.remaining.le
  linarith only [mul_le_mul_of_nonneg_left g.s_le (mul_pos hp g.s_pos).le,
    mul_pos hp g.s_pos]

theorem FrameAt.at_site (h : FrameAt g c) (s : Bool) (p : Point) (ω : Inputs) (t : ℤ) :
    |normal c s (pointAt (((c.label s).route p).site ω) t)-normal c s (origin p)| ≤
      g.s/1000 := by
  have hv := ((c.label s).tracks p ω t).trans h.radius_le
  have h₀ : (t : ℝ)/c.f.layers * c.f.drift = c.f.slope*t := by
    rw [← c.scale.winds]
    have := c.layers
    field_simp
  have h₁ : (p.1:ℝ)/c.f.layers * c.f.drift = c.f.slope*p.1 := by
    rw [← c.scale.winds]
    have := c.layers
    field_simp
  have hd := c.scale.drift_real
  have hx : (((c.label s).route p).site ω t:ℝ)/c.f.drift * c.f.drift =
      ((c.label s).route p).site ω t := div_mul_cancel₀ _ hd.ne'
  have hy : (p.2:ℝ)/c.f.drift * c.f.drift = p.2 := div_mul_cancel₀ _ hd.ne'
  rw [← mul_le_mul_iff_left₀ hd,← abs_of_pos hd,← abs_mul]
  rw [abs_of_pos hd]
  cases s <;>
    simp only [normal,Bool.false_eq_true,ite_false,ite_true,along,across,pointAt,origin,
      space_site,time_site,abs_le,Setup.label,Label.frame,Frame.line,Frame.flip] at * <;>
    constructor <;> linarith only [hv,h₀,h₁,hx,hy]

theorem FrameAt.tracks (h : FrameAt g c)
    (hv : Through (((c.label s).route p).site ω) v) :
    |normal c s v-normal c s (origin p)| ≤ g.s/1000 := by
  cases v with
  | site t x =>
    rw [Through] at hv
    rw [← hv]
    exact h.at_site _ _ _ _
  | mid t x =>
    have h₀ := abs_le.mp (h.at_site s p ω t)
    have h₁ := abs_le.mp (h.at_site s p ω (t+1))
    unfold pointAt at h₀ h₁
    rw [abs_le]
    rcases hv with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rw [ha] at h₀ <;> rw [hb] at h₁ <;>
      constructor <;> linarith only [h₀,h₁,normal_mid c s t x]

def tile (i j : ℤ) : Point := (i+j,i-j)

theorem tile_add (i j a b : ℤ) : tile i j + tile a b = tile (i+a) (j+b) := by
  ext <;> simp [tile] <;> omega

theorem tile_neg (i j : ℤ) : -tile i j = tile (-i) (-j) := by
  ext <;> simp [tile] <;> omega

theorem origin_coords (c : Setup) (i j : ℤ) :
    time c (origin (c.base (tile i j))) = (i:ℝ)+j ∧
      space c (origin (c.base (tile i j))) = (i:ℝ)-j := by
  rw [origin,time_site,space_site,Setup.base,tile]
  have := c.layers
  have := c.drift
  simp only [Int.cast_mul,Int.cast_natCast,Int.cast_add,Int.cast_sub]
  constructor <;> field_simp

theorem shift_coords (c : Setup) (i j : ℤ) (v : Vertex) :
    time c (v.shift (c.base (tile i j))) = time c v+((i:ℝ)+j) ∧
      space c (v.shift (c.base (tile i j))) = space c v+((i:ℝ)-j) := by
  obtain ⟨ht,hs⟩ := origin_coords c i j
  rw [origin,time_site] at ht
  rw [origin,space_site] at hs
  rw [time_shift,space_shift,ht,hs]
  exact ⟨rfl,rfl⟩

theorem shift_along (c : Setup) (i j : ℤ) (v : Vertex) :
    along c (v.shift (c.base (tile i j))) = along c v+i := by
  rw [along,along,(shift_coords c i j v).1,(shift_coords c i j v).2]
  ring

theorem shift_across (c : Setup) (i j : ℤ) (v : Vertex) :
    across c (v.shift (c.base (tile i j))) = across c v+j := by
  rw [across,across,(shift_coords c i j v).1,(shift_coords c i j v).2]
  ring

theorem shift_ordinate (g : Grid) (c : Setup) (i j : ℤ) (v : Vertex) :
    ordinate g c (v.shift (c.base (tile i j))) = ordinate g c v+g.s*i+j := by
  rw [ordinate,ordinate,shift_along,shift_across]
  ring

end
end KPZ.Sharp
