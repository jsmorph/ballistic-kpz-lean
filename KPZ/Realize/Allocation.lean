module

public import KPZ.Realize.Boost

@[expose] public section

namespace KPZ.Realize

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Tests Hull

variable {P J r t m T : ℕ} {u θ ξ p : ℝ}

def cyclesAt (t : ℕ) (θ : ℝ) (T : ℕ) := ⌊(T:ℝ)/(t*(1+θ))⌋₊

theorem cycles_tendsto (ht : 0 < t) (hθ : 0 < θ) : Tendsto (cyclesAt t θ) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const (by positivity))

structure Allocation (P J r t m T : ℕ) (u θ : ℝ) : Prop where
  pos : 0 < T
  main : t*m ≤ T
  ready : J ≤ T-t*m
  lower : θ*T/2 ≤ ((T-t*m:ℕ):ℝ)
  upper : ((T-t*m:ℕ):ℝ) ≤ 2*θ*T
  align : |u*(1+θ)*t*m-u*T| ≤ θ/32*T
  pad : (r:ℝ)+31010+3*P+1 ≤ θ*T

theorem allocation (P J r : ℕ) (u : ℝ) (ht : 0 < t) (hθ : 0 < θ) (hθ' : θ ≤ 1) :
    ∀ᶠ T : ℕ in atTop, Allocation P J r t (cyclesAt t θ T) T u θ := by
  have h₀ : 0 < (t:ℝ)*(1+θ) := by positivity
  filter_upwards [eventually_gt_atTop 0,
    eventual_small J (show 0 < θ/2 by positivity),
    eventual_small (t*(1+θ)) hθ,
    eventual_small (|u| *(t*(1+θ))) (show 0 < θ/32 by positivity),
    eventual_small ((r:ℝ)+31010+3*P+1) hθ] with T hT hr hL ha hw
  let m := cyclesAt t θ T
  have h₁ : (m:ℝ)*(t*(1+θ)) ≤ T :=
    (le_div_iff₀ h₀).mp (Nat.floor_le (by positivity))
  have h₂ : (T:ℝ) < (m+1)*(t*(1+θ)) :=
    (div_lt_iff₀ h₀).mp (Nat.lt_floor_add_one _)
  have hm : (t:ℝ)*m ≤ T := by
    linarith only [h₁,show 0 ≤ (m:ℝ)*t*θ by positivity]
  have hm' : t*m ≤ T := by exact_mod_cast hm
  have hl : θ*T/2 ≤ ((T-t*m:ℕ):ℝ) := by
    rw [Nat.cast_sub hm',Nat.cast_mul]
    linarith only [h₁,mul_le_of_le_one_left (sub_nonneg.mpr hm) hθ']
  refine ⟨hT,hm',?_,hl,?_,?_,hw⟩
  · have h : (J:ℝ) ≤ ((T-t*m:ℕ):ℝ) := by linarith only [hl,hr]
    exact_mod_cast h
  · rw [Nat.cast_sub hm',Nat.cast_mul]
    linarith only [h₂,hL,mul_le_mul_of_nonneg_left hm hθ.le]
  rw [show u*(1+θ)*t*m-u*T = -(u*(T-m*(t*(1+θ)))) by ring,
    abs_neg,abs_mul,abs_of_nonneg (sub_nonneg.mpr h₁)]
  exact (mul_le_mul_of_nonneg_left (show (T:ℝ)-m*(t*(1+θ)) ≤ t*(1+θ) by
    linarith only [h₂]) (abs_nonneg u)).trans ha

namespace Allocation

variable (h : Allocation P J r t m T u θ) (hs : SmallReserve P u ξ p θ)

include h in
theorem length : (t:ℝ)*m ≤ T := by exact_mod_cast h.main

include h hs in
theorem prob (c : Setup) (j : ℤ) (hx : 0 < ξ) :
    (inputs c.Λ).real {ω | ξ/2*T ≤ funds c P (finish T j) (2*(T-t*m)) ω} ≤ p/2 := by
  have hT := h.pos
  apply funds_tail _ _ (by positivity)
  have h₁ : (↑(2*(T-t*m)):ℝ)+1 ≤ 5*θ*T := by
    rw [Nat.cast_mul,Nat.cast_ofNat]
    linarith only [h.upper,h.pad,Nat.cast_nonneg (α := ℝ) r,Nat.cast_nonneg (α := ℝ) P]
  linarith only [mul_le_mul_of_nonneg_left h₁ (chainBound_pos P).le,
    mul_le_mul_of_nonneg_right hs.fee (Nat.cast_nonneg T)]

end Allocation

end
end KPZ.Realize
