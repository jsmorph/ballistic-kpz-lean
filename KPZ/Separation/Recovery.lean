module

public import KPZ.Separation.Growth

@[expose] public section

namespace KPZ.Separation

open Real Filter Topology Road
noncomputable section

namespace PriceScales

variable (a : PriceScales)

def bounds : ComparisonBounds where
  U := 1+5*a.δ
  c := 1/a.ratio
  C := 2
  lo := a.f/2
  hi := 1-a.δ/100
  D := a.f/a.ratio
  expansion := by linarith [a.spacing.pos]
  positive := one_div_pos.mpr a.ratio_pos
  factor := by norm_num
  lower := half_pos a.factor
  upper := by linarith [a.spacing.pos]
  allowance := (div_pos a.factor a.ratio_pos).le

def error := min (a.δ/10) (a.f/2)

theorem error_pos : 0 < a.error :=
  lt_min (div_pos a.spacing.pos (by norm_num)) (half_pos a.factor)

theorem allowance : (1+a.s)*(a.bounds.D + a.error) ≤ a.f := by
  have hd : a.bounds.D ≤ a.f/4 :=
    div_le_div_of_nonneg_left a.factor.le (by norm_num) (by linarith [a.ratio_lower,a.large])
  have he : a.error ≤ a.f/2 := min_le_right _ _
  have hp := add_nonneg a.bounds.allowance a.error_pos.le
  linarith [mul_le_mul_of_nonneg_right a.params.small.le hp,a.factor]

end PriceScales

variable {a : PriceScales} {Λ Λ₀ i j n k m : ℕ} {w X : ℕ → ℝ} {N : ℕ → ℕ}

def pair (a : PriceScales) (Λ : ℕ) (w X : ℕ → ℝ) (i j n k : ℕ) : PeriodPair :=
  ⟨Λ,n,X i,k,X j,center a.δ w (i+1),a.rate i*n⟩

theorem LeastPrices.comparable (h : LeastPrices a Λ w N X) (hl : Λ₀ ≤ Λ)
    (hij : i ≤ j) (he : ¬ Sharp a.δ w i)
    (hn : Admissible a.M n (X i)) (hk : Admissible a.M k (X j))
    (h₁ : price Λ a.s n (X i) ≤ a.rate i*n)
    (h₂ : price Λ a.s k (X j) ≤ 2*(a.rate i*n)) :
    Comparable a.s a.M Λ₀ a.bounds (pair a Λ w X i j n k) := by
  have hw := h.toWidths
  have hx := (h.valid i).band
  obtain ⟨hu,hu'⟩ := hx.expanded hw a.spacing
  obtain ⟨ht,ht'⟩ := hx.exceptional hw a.spacing he
  refine ⟨hl,hn,hk,mul_pos (a.rate_pos _) (Nat.cast_pos.mpr hn.length),
    h₁,hu',?_,h₂,h.narrower hij,ht,ht',?_⟩
  · have hd := (h.value (i+1)).symm.le.trans (deficit_mono h.penalty (h.pos _).le hu hu')
    change 1/a.ratio * (a.rate i*n) ≤ _
    rw [PriceScales.rate,← mul_assoc,← mul_assoc,one_div,inv_mul_cancel₀ a.ratio_pos.ne',
      one_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)
  obtain ⟨hp,hp'⟩ := center_fits hw a.spacing (i+1)
  have hc := (half_pos (h.pos (i+2))).trans_le hp
  have hs := (mul_le_of_le_one_left hc.le a.slope_bounds.2).trans hp'
  have hd := (deficit_mono h.penalty (mul_pos a.slope_bounds.1 hc).le hs
    (h.le_one _)).trans_eq (h.value _)
  rw [level_succ] at hd
  change _ ≤ a.f/a.ratio*(a.rate i*n)
  rw [PriceScales.rate,← mul_assoc,← mul_assoc,div_mul_cancel₀ _ a.ratio_pos.ne']
  rw [mul_comm _ (n:ℝ)]
  exact mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg n)

theorem LeastPrices.recover (h : LeastPrices a Λ w N X) (hm : 0 < m)
    (hs : a.H ≤ n*w (i+2))
    (hr : Recovered a.s a.M a.bounds.D a.error (pair a Λ w X i j n k) m) :
    budget a N (i+1) ≤ a.f*m*(a.rate i*n) := by
  obtain ⟨y,ha,hb,hp⟩ := hr
  dsimp only [pair] at ha hb hp
  have hv : Eligible a Λ w (i+1) (m*n) y := by
    refine ⟨ha,?_,?_,?_⟩
    · obtain ⟨hc,hc'⟩ := center_fits h.toWidths a.spacing (i+1)
      have ht := (half_pos (h.pos (i+2))).trans_le hc
      rw [div_sub_one ht.ne',abs_div,abs_of_pos ht,div_le_iff₀ ht] at hb
      exact hb.trans (mul_le_mul (min_le_left _ _) hc' ht.le (div_nonneg a.spacing.pos.le
        (by norm_num)))
    · exact hs.trans (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.le_mul_of_pos_left n hm)) (h.pos _).le)
    · apply hp.trans
      rw [Nat.cast_mul,a.rate_succ]
      have := a.rate_pos i
      linarith only [mul_le_mul_of_nonneg_right a.allowance
        (by positivity : 0 ≤ (m:ℝ)*(a.rate i*n))]
  have hh := mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (h.least _ _ _ hv)) (a.rate_pos (i+1)).le
  rw [Nat.cast_mul,a.rate_succ] at hh
  rw [budget,a.rate_succ]
  exact hh.trans_eq (by ring)

end
end KPZ.Separation
