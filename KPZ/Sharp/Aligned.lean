module

public import KPZ.Sharp.Schedule

@[expose] public section

namespace KPZ.Sharp

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Junction Hull Panels Lower

def change (c : Setup) (X : ℤ → ℤ) (ω : Inputs) (M : ℕ → Marked) (t : ℕ) :=
  debit c X ω (M (t+1))-debit c X ω (M t)

structure Aligned (g : Grid) (c : Setup) (X : ℤ → ℤ) (J P h : ℕ) (ω : Inputs)
    (M : ℕ → Marked) (I : ℕ → ℤ) (u v : ℕ) (k : ℤ) (a : Fin g.rows) : Prop
    extends Schedule g c X J P h ω M I where
  grid : FrameAt g c
  strip : Confined g c X (u*h) (v*h) (k+a)

namespace Aligned

variable {g : Grid} {c : Setup} {ω : Inputs} {X : ℤ → ℤ}
  {J P h t u v : ℕ} {M : ℕ → Marked} {I : ℕ → ℤ} {k : ℤ}
  {a : Fin g.rows} {A B : ℝ} (s : Aligned g c X J P h ω M I u v k a)

include s

theorem within (hl : u ≤ t) (hr : t < v) :
    Here c X (u*h) (v*h) (M t).point := by
  have hd := s.gap
  have h₁ := Nat.mul_le_mul_right h hl
  have h₂ := Nat.mul_le_mul_right h hr
  rw [Nat.succ_mul] at h₂
  have ha := s.atMark t
  refine ⟨ha.hit.2,le_trans (mul_le_mul_of_nonneg_left ((layer_mono c).monotone h₁)
    (by norm_num)) ha.lo,?_⟩
  have hh : c.row (M t).point < moment c (Panels.layer c (v*h)) := by
    rw [moment_layer]
    have := ha.hi
    omega
  exact (c.height_lt hh).le

theorem wall_mark (hl : u ≤ t) (hr : t < v) :
    OnWall c (I t) ω (M t).point ∧ labelAt c (I t) (M t).point ω = M t := by
  have hd := s.gap
  have h₁ := Nat.mul_le_mul_right h hl
  have h₂ := Nat.mul_le_mul_right h hr
  rw [Nat.succ_mul] at h₂
  refine (s.atMark t).found (k+a) fun w hw => s.strip w ⟨hw.1,?_,?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_left ((layer_mono c).monotone h₁)
      (by norm_num)) hw.2.1
  exact hw.2.2.trans (mul_le_mul_of_nonneg_left ((layer_mono c).monotone
    (show t*h+2*J ≤ v*h by omega)) (by norm_num))

theorem time (hl : u ≤ t) (hr : t < v) :
    (t:ℝ)*h-2 ≤ levelTime g (I t) k ∧ levelTime g (I t) k ≤ (t:ℝ)*h+2*J+2 := by
  have he := abs_le.mp ((s.wall_mark hl hr).1.time_bound s.grid (s.strip _ (s.within hl hr)))
  have hf := (s.atMark t).time
  rw [Nat.cast_mul] at hf
  rw [levelTime,Int.cast_add,Int.cast_natCast] at he
  rw [levelTime]
  constructor <;> linarith only [he,hf,phase_bounds a,g.s_le]

theorem next (hl : u ≤ t) (hr : t+1 < v) :
    I t < I (t+1) ∧ (I (t+1):ℝ) - I t ≤ 3*h := by
  have hd : (4:ℝ)*J+100 ≤ h := by exact_mod_cast s.gap
  have ha := s.time hl (by omega : t < v)
  have hb := s.time (by omega : u ≤ t+1) hr
  rw [Nat.cast_add,Nat.cast_one] at hb
  constructor
  · apply lt_of_not_ge
    intro hh
    linarith only [ha,hb,hd,(levelTime_mono g k).mpr hh,Nat.cast_nonneg (α := ℝ) J]
  apply le_of_mul_le_mul_left _ g.remaining
  unfold levelTime at ha hb
  linarith only [ha,hb,hd,Nat.cast_nonneg (α := ℝ) J,
    mul_le_mul_of_nonneg_right g.s_le (Nat.cast_nonneg h)]

theorem price (hl : u ≤ t) (hr : t+1 < v) (hx : steps X) (ha : 0 ≤ A) :
    let z := bill g c (I t) (I (t+1)) (k+a) A B ω
    z + B*Panels.bit (change c X ω M t < z) ≤ 3*h*A := by
  obtain ⟨hi,hj⟩ := s.next hl hr
  have hu := s.within hl (by omega : t < v)
  have hv := s.within (by omega : u ≤ t+1) hr
  obtain ⟨hw,he⟩ := s.wall_mark hl (by omega : t < v)
  obtain ⟨hw',he'⟩ := s.wall_mark (by omega : u ≤ t+1) hr
  have hn : 0 ≤ (M t).point.height := by
    have hh : 0 ≤ Panels.layer c (u*h) := by unfold Panels.layer; positivity
    exact (by linarith only [hu.2.1,hh])
  have ht := s.ordered (Nat.lt_succ_self t)
  have hd : Coherent g c X (k+a) (M t).point (M (t+1)).point :=
    fun w hw h₁ h₂ => s.strip w ⟨hw,hu.2.1.trans h₁,h₂.trans hv.2.2⟩
  have hf := bill_or_loss s.grid hx hu.1 hw hn ha B hi hv.1 hw' ht hd
  rw [he,he'] at hf
  intro z
  by_cases h : change c X ω M t < z
  · rw [Panels.bit,ite_eq_left h,mul_one]
    exact (hf.resolve_left h.not_ge).trans (mul_le_mul_of_nonneg_right hj ha)
  rw [Panels.bit,ite_eq_right h,mul_zero,add_zero]
  exact (bill_bound _ _ _ _ _ _ hi.le).trans (mul_le_mul_of_nonneg_right hj ha)

end Aligned

end
end KPZ.Sharp
