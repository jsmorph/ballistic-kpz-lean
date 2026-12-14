module

public import KPZ.Witness.Strip
public import KPZ.Witness.Units
public import KPZ.StripEvent

@[expose] public section

namespace KPZ.Witness

open MeasureTheory Filter
open scoped ENNReal
noncomputable section

namespace Grid

variable {G : Grid} {z : Label} {a j n : ℕ} {x : ℤ} {c R : ℝ}
  {u v : List History} {w : List Mark}

def residual (G : Grid) (z : Label) (j : ℕ) := G.center z j - G.b*j

theorem residual_close (G : Grid) (z : Label) (j : ℕ) :
    |G.residual z j - G.axis z| ≤ 1 := by
  rw [residual,center,abs_le]
  constructor <;>
    linarith [Int.floor_le (G.b*j+G.axis z),Int.lt_floor_add_one (G.b*j+G.axis z)]

theorem time_close (h : a ≤ j*G.d + G.d) (h' : j*G.d ≤ a + G.d) :
    |G.time a - j| ≤ 1 := by
  have hm := G.time_mono h
  have hn := G.time_mono h'
  have he : G.time G.d = 1 := by simpa using G.time_mul 1
  rw [time_add,time_mul,he] at hm
  rw [time_add,time_mul,he] at hn
  rw [abs_le]
  constructor <;> linarith

theorem band_at (hs : |G.rel a x - G.axis z| ≤ 3*G.s)
    (hc : |c-G.axis z| ≤ 1) (ht : |G.time a - j| ≤ 1) (hR : 4*G.s ≤ R) :
    x ∈ band (c+G.b*j) R := by
  have hb : |G.b * (G.time a - j)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) ht).trans G.hb.le
  rw [mem_band,abs_le]
  rw [rel,abs_le] at hs
  rw [abs_le] at hb hc
  constructor <;> linarith [G.hs]

theorem Within.cross (h : G.Within z u.length x w) (hw : Run x w)
    (hc : |c-G.axis z| ≤ 1) (hR : 4*G.s ≤ R)
    (hl : j*G.d ≤ u.length) (hl' : u.length ≤ j*G.d + G.d)
    (hu : u.length+w.length ≤ (j+n)*G.d) (hu' : (j+n)*G.d ≤ u.length+w.length+G.d) :
    Cross (c+G.b*j) G.b R (units G.d n ((u ++ w.map Mark.raw ++ v).drop (j*G.d)))
      x (x+net w) (gain w) := by
  refine ⟨band_at h.start hc (time_close hl' (by omega)) hR,?_,?_⟩
  · rw [units_length,add_assoc,← mul_add,← Nat.cast_add]
    exact band_at h.stop hc (time_close (by omega) hu') hR
  · rw [tube_units G.hd]
    have hu₁ : u.length + (w.map Mark.raw).length ≤ j*G.d+n*G.d := by
      rw [List.length_map,← add_mul]
      exact hu
    apply Leg.mono _ (trace_segment (tickBand G.d c G.b R) hl hu₁)
    apply hw.restrict_leg
    intro l r he
    apply band_at (h.2.2 _ _ he) hc _ hR
    exact time_close (Nat.lt_div_mul_add G.hd).le
      ((Nat.div_mul_le_self _ _).trans (Nat.le_add_right _ _))

theorem Within.round (h : G.Within z a x w) :
    ∃ j n : ℕ, G.base z ≤ j ∧ j+n ≤ G.base z + 3*G.L ∧
      j*G.d ≤ a ∧ a ≤ j*G.d + G.d ∧
      a+w.length ≤ (j+n)*G.d ∧ (j+n)*G.d ≤ a+w.length+G.d := by
  let j := a/G.d
  let e := G.base z + 3*G.L
  have hm : a+w.length ≤ e*G.d := by
    simp only [e,add_mul,mul_assoc]
    exact h.2.1
  have hj : G.base z ≤ j := (Nat.le_div_iff_mul_le G.hd).mpr h.1
  have hl : j*G.d ≤ a := Nat.div_mul_le_self _ _
  have he : j ≤ e := Nat.le_of_mul_le_mul_right (by omega) G.hd
  have hu : a+w.length ≤ (j+(e-j))*G.d := by rwa [Nat.add_sub_of_le he]
  have hex : ∃ n : ℕ, a+w.length ≤ (j+n)*G.d := ⟨e-j,hu⟩
  have h₁ := Nat.find_min' hex hu
  refine ⟨j,Nat.find hex,hj,by change j+Nat.find hex ≤ e; omega,hl,
    (Nat.lt_div_mul_add G.hd).le,Nat.find_spec hex,?_⟩
  rcases hn : Nat.find hex with _|n
  · rw [add_zero]
    omega
  · have hm' := Nat.find_min hex (m := n) (by omega)
    rw [← add_assoc,Nat.succ_mul]
    omega

end Grid

end
end KPZ.Witness
