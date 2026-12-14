module

public import KPZ.Realize.Choice

@[expose] public section

namespace KPZ.Realize

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Tests Hull

variable {c : Setup} {P T R : ℕ} {u a ξ q : ℝ} {ω : Inputs} {j : ℤ}

theorem row_bound {v : Vertex} {w : List Vertex}
    (hf : c.Follows ω (c.junction P 0 ω) (c.junction P (finish T j) ω) q w)
    (hv : v ∈ c.node P 0 ω :: w) :
    -15503 ≤ c.row v ∧ c.row v ≤ (T:ℤ)+15503 := by
  have h₁ := c.node_row P 0 ω
  have h₂ := c.node_row P (finish T j) ω
  obtain ⟨_,_,_,_,_,_,hl,hr⟩ := hf.choose_spec.1.split hv
  have ha : c.row (c.node P 0 ω) ≤ c.row v := c.row_mono hl.time
  have hb : c.row v ≤ c.row (c.node P (finish T j) ω) := c.row_mono hr.time
  simp only [Prod.fst_zero,finish,abs_le] at h₁ h₂ hb
  omega

theorem strip_box {v : Vertex} (ht : 15503 ≤ T) (hr : 2+2*|u|+ξ ≤ (R:ℝ)) (hx : 0 < ξ)
    (h : v ∈ strip c u 0 (ξ*T)) (hv : -15503 ≤ c.row v ∧ c.row v ≤ (T:ℤ)+15503) :
    v ∈ c.square 0 ((R+2)*T) := by
  have h₁ : |(c.row v:ℝ)| ≤ 2*T := by
    exact_mod_cast (show |c.row v| ≤ 2*(T:ℤ) by rw [abs_le]; omega)
  have h₂ : |u*(c.row v:ℝ)| ≤ |u| * (2*T) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h₁ (abs_nonneg u)
  simp only [strip,Set.mem_ofPred_eq,add_zero] at h
  have h₃ : |(c.column v:ℝ)| ≤ R*T := by
    linarith only [abs_sub_abs_le_abs_sub (c.column v:ℝ) (u*c.row v),h,h₂,
      mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg T),Nat.cast_nonneg (α := ℝ) T]
  have h₄ : |(c.row v:ℝ)| ≤ R*T :=
    h₁.trans (mul_le_mul_of_nonneg_right (by linarith only [hr,hx,abs_nonneg u])
      (Nat.cast_nonneg T))
  apply Setup.square_mono (R := R*T+2) (by rw [add_mul]; omega)
  apply c.around_square
  simp only [Setup.around,Set.mem_ofPred_eq,distance_bounds,Setup.tile,Prod.fst_zero,
    Prod.snd_zero,sub_zero]
  exact ⟨by exact_mod_cast h₄,by exact_mod_cast h₃⟩

theorem floor_near (u : ℝ) (T : ℕ) : |(⌊u*T⌋:ℤ)-u*(T:ℝ)| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith only [Int.floor_le (u*T),Int.lt_floor_add_one (u*T)]

theorem Reaches.in_box (h : Reaches c P T u a ξ ⌊u*T⌋ ω)
    (ht : 15503 ≤ T) (hr : 2+2*|u|+ξ ≤ (R:ℝ)) (hx : 0 < ξ) :
    ∃ q, Feasible c P T (R+2) ω ⌊u*T⌋ q ∧ q ≤ (a+ξ)*T := by
  obtain ⟨q,w,hf,hq,hv⟩ := h
  refine ⟨q,⟨?_,w,hf,fun v hw => strip_box ht hr hx (hv v hw) (row_bound hf hw)⟩,hq⟩
  have hT : (1:ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by omega)
  have h₁ : |((⌊u*T⌋:ℤ):ℝ)| ≤ (R+2)*T := by
    have h₂ := abs_sub_abs_le_abs_sub ((⌊u*T⌋:ℤ):ℝ) (u*T)
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) T)] at h₂
    have hu : |u| ≤ R := by linarith only [hr,hx,abs_nonneg u]
    linarith only [hT,h₂,floor_near u T,mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg T)]
  exact_mod_cast h₁

theorem Reaches.lower (h : Reaches c P T u a ξ ⌊u*T⌋ ω)
    (ht : 15503 ≤ T) (hr : 2+2*|u|+ξ ≤ (R:ℝ)) (hx : 0 < ξ) (b : ℝ) :
    (b*u-a-ξ)*T-|b| ≤ X c P T (R+2) b ω := by
  obtain ⟨q,hf,hq⟩ := h.in_box ht hr hx
  have he := mul_le_mul_of_nonneg_left (floor_near u T) (abs_nonneg b)
  rw [← abs_mul,mul_one,abs_le] at he
  linarith only [he.1,hq,hf.le_X b]

end
end KPZ.Realize
