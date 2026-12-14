module

public import KPZ.Lower.Speed
public import KPZ.Realize.Fallback

@[expose] public section

namespace KPZ.Lower

open Penalty Road Local Junction Realize
noncomputable section

def time (c : Setup) (v : Vertex) : ℝ := v.height / (2*(c.f.layers:ℝ))

def space (c : Setup) (v : Vertex) : ℝ := v.position / (2*(c.f.drift:ℝ))

variable (c : Setup) (v : Vertex)

theorem time_bounds : (c.row v:ℝ) ≤ time c v ∧ time c v < c.row v + (1:ℝ) := by
  have hd : (0:ℝ) < 2*c.f.layers := by exact_mod_cast c.denom_pos
  rw [time,le_div_iff₀ hd,div_lt_iff₀ hd]
  exact_mod_cast And.intro (c.row_lower v) (c.row_upper v)

theorem space_bounds : (c.column v:ℝ) ≤ space c v ∧ space c v < c.column v + (1:ℝ) := by
  have hd : (0:ℝ) < 2*c.f.drift := by have := c.drift; positivity
  have hl : c.column v * (2*c.f.drift) ≤ v.position ∧
      v.position < (c.column v+1) * (2*c.f.drift) := by
    have h := c.site_range v
    rw [mul_left_comm, mul_left_comm (c.column v+1)]
    cases v <;> simp only [cell,Vertex.position] at h ⊢ <;> omega
  rw [space,le_div_iff₀ hd,div_lt_iff₀ hd]
  exact_mod_cast hl

def linear (h K : ℝ) (c : Setup) (v : Vertex) := h*space c v - K*time c v

theorem linear_error (h K : ℝ) :
    |linear h K c v - line h K (c.tile v)| ≤ |h|+|K| := by
  have hx := space_bounds c v
  have ht := time_bounds c v
  simp only [linear,line,Setup.tile]
  rw [sub_sub_sub_comm,← mul_sub,← mul_sub]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul]
  apply add_le_add
  · apply mul_le_of_le_one_right (abs_nonneg _)
    rw [abs_le]
    constructor <;> linarith
  apply mul_le_of_le_one_right (abs_nonneg _)
  rw [abs_le]
  constructor <;> linarith

theorem tube_error {u ξ : ℝ} {T : ℕ} (hv : v ∈ strip c u 0 (ξ/2*T))
    (ht : 1+|u| ≤ ξ/2*T) : |space c v - u*time c v| ≤ ξ*T := by
  have he := linear_error c v 1 u
  simp only [linear,line,Setup.tile,one_mul,abs_one] at he
  simp only [strip,Set.mem_ofPred_eq,add_zero] at hv
  linarith only [he,hv,ht,abs_sub_abs_le_abs_sub (space c v-u*time c v)
    ((c.column v:ℝ)-u*c.row v)]

end
end KPZ.Lower
