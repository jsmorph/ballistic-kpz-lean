module

public import KPZ.Realize.Allocation

@[expose] public section

namespace KPZ.Realize

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Tests Hull

variable {P J r t m T i D : ℕ} {u b θ ξ p a : ℝ} {c : Setup}
  {ω : Inputs} {z : Point} {v : Vertex}

def strip (c : Setup) (u b W : ℝ) : Set Vertex :=
  {v | |(c.column v:ℝ)-(u*c.row v+b)| ≤ W}

theorem near_line (h : v ∈ c.around z D) (u b : ℝ) :
    |(c.column v:ℝ)-(u*c.row v+b)| ≤ |(z.2:ℝ)-(u*z.1+b)| + (1+|u|)*D := by
  obtain ⟨ht,hx⟩ := distance_bounds.mp (show Lattice.distance z (c.tile v) ≤ D from h)
  simp only [Setup.tile] at ht hx
  have ht' : |(c.row v:ℝ)-z.1| ≤ D := by exact_mod_cast ht
  have hx' : |(c.column v:ℝ)-z.2| ≤ D := by exact_mod_cast hx
  have hu : |u*((c.row v:ℝ)-z.1)| ≤ |u| *D := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ht' (abs_nonneg _)
  have hz := abs_le.mp (le_refl |(z.2:ℝ)-(u*z.1+b)|)
  rw [abs_le] at hu hx' ⊢
  constructor <;> linarith only [hu.1,hu.2,hx'.1,hx'.2,hz.1,hz.2]

theorem run_in {S : Set Vertex} (f : Strategy c P t r)
    (h : ∀ i ≤ m, c.square (finish (t*i) ((f.runs i).j ω)) (r+31009) ⊆ S) :
    Travel c P ω 0 (finish (t*m) ((f.runs m).j ω)) ((f.runs m).q ω+(f.runs m).e ω) S := by
  induction m with
  | zero =>
    simp only [Strategy.runs,Strategy.empty,Nat.mul_zero,zero_add,
      show finish 0 0 = 0 by simp [finish]] at h ⊢
    have hx := h 0 le_rfl
    simp only [Strategy.runs,Strategy.empty,Nat.mul_zero,
      show finish 0 0 = 0 by simp [finish]] at hx
    exact Travel.wait c P ω 0 (hx (Setup.square_mono (by omega)
      (c.around_square _ 31007 (c.node_distance P 0 ω))))
  | succ m ih =>
    have h₁ := ih (fun i hi => h _ (Nat.le_succ_of_le hi))
    have h₂ := (f.runs_step m ω).mono le_rfl (h m m.le_succ)
    apply (h₁.append h₂).mono _ (Set.Subset.refl _)
    exact (add_add_add_comm _ _ _ _).le

namespace Allocation

variable {f : Strategy c P t r} (h : Allocation P J r t m T u θ) (hs : SmallReserve P u ξ p θ)
  (hg : Good f (u*(1+θ),a+ξ/4) (θ/32) m ω)

include h hs hg in
theorem endpoint :
    |((f.runs m).j ω:ℝ)-u*T| ≤ θ/16*T := by
  apply (abs_sub_le _ (u*(1+θ)*t*m) _).trans
  have hj := hg.track m le_rfl
  simp only at hj
  linarith only [hj,h.align,mul_le_mul_of_nonneg_left h.length hs.pos.le]

include h hs hg in
theorem center (hi : i ≤ m) :
    |((f.runs i).j ω:ℝ)-u*(t*i)| ≤ 2*(1+|u|)*θ*T := by
  apply (abs_sub_le _ (u*(1+θ)*t*i) _).trans
  rw [show u*(1+θ)*t*i-u*(t*i) = u*(θ*t*i) by ring,abs_mul,
    abs_of_nonneg (show 0 ≤ θ*t*i by have := hs.pos; positivity)]
  have hj := hg.track i hi
  simp only at hj
  have hti := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi) (Nat.cast_nonneg (α := ℝ) t)).trans
    h.length
  linarith only [hj,mul_le_mul_of_nonneg_left h.length hs.pos.le,
    mul_le_mul_of_nonneg_left hti (mul_nonneg (abs_nonneg u) hs.pos.le),
    mul_nonneg hs.pos.le (Nat.cast_nonneg T),
    mul_nonneg (mul_nonneg (abs_nonneg u) hs.pos.le) (Nat.cast_nonneg T)]

include h hs hg in
theorem in_strip (hi : i ≤ m) (hd : (D:ℝ) ≤ 3*θ*T) :
    c.around (finish (t*i) ((f.runs i).j ω)) D ⊆ strip c u 0 (ξ*T) := by
  intro v hv
  apply (near_line hv u 0).trans
  simp only [finish,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,add_zero]
  have hw := mul_le_mul_of_nonneg_right hs.width (Nat.cast_nonneg T)
  have he := mul_le_mul_of_nonneg_left hd (show 0 ≤ 1+|u| by positivity)
  linarith only [h.center hs hg hi,hw,he,
    mul_nonneg (mul_nonneg (show 0 ≤ 1+|u| by positivity) hs.pos.le) (Nat.cast_nonneg T)]

end Allocation

end
end KPZ.Realize
