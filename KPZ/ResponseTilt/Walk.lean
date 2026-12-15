module

public import KPZ.ResponseTilt.Depth

@[expose] public section

namespace KPZ.ResponseTilt

open Response
open scoped NNReal
noncomputable section

theorem shift_walk {i : ℤ} {R : ℕ} (hi : i ∈ window 0 R) (x : Heights) (p : ℝ) :
    walk i (fun j => if j ∈ edges 0 R then x j + p else x j) = walk i x + p*i := by
  rw [mem_window] at hi
  have hs (a b : ℤ) (ha : -(R:ℤ) ≤ a) (hb : b ≤ R) :
      (∑ j ∈ Finset.Ioc a b, if j ∈ edges 0 R then x j + p else x j) =
        (∑ j ∈ Finset.Ioc a b, x j) + (b-a).toNat * p := by
    rw [← Int.card_Ioc,← nsmul_eq_mul,← Finset.sum_const,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_Ioc] at hj
    exact ite_eq_left (by rw [mem_edges]; omega)
  have he : (((i-0).toNat:ℝ) - ((0-i).toNat:ℝ)) = i := by
    exact_mod_cast (show ((i-0).toNat:ℤ) - ((0-i).toNat:ℤ) = i by omega)
  unfold walk
  rw [hs 0 i (by omega) (by omega),hs i 0 (by omega) (by omega)]
  linear_combination p*he

theorem shift_gain {ω : Slice} (h : Equilibrium.Regular ω) (x : Heights) (t : ℝ≥0)
    (p : ℝ) {R : ℕ} (hr : reach ω ≤ R) :
    gain walk t 0 ((fun j => if j ∈ edges 0 R then x j + p else x j),ω) =
      gain (fun i x => walk i x + p*i) t 0 (x,ω) := by
  have hd (B : Box) := (le_reach h B).trans hr
  simp only [gain,walk_zero,Int.cast_zero,mul_zero,add_zero,sub_zero]
  rw [← initialOutput_of_depth _ _ h t hd,← initialOutput_of_depth _ _ h t hd]
  unfold initialOutput pricedMax
  apply Finset.sup'_congr _ rfl
  intro i hi
  simp only [candidate,shift_walk hi,walk_zero,Int.cast_zero,mul_zero,add_zero]

theorem cap_gain {ω : Slice} (h : Equilibrium.Regular ω) (x : Heights) (t : ℝ≥0)
    (p : ℝ) (R : ℕ) :
    gain walk t 0 ((fun j => if j ∈ edges 0 R then x j + p else x j),ω) =
      gain walk t 0 ((fun j => if j ∈ edges 0 (min R (reach ω)) then x j + p else x j),ω) := by
  rcases le_total R (reach ω) with hr|hr
  · rw [min_eq_left hr]
  rw [min_eq_right hr,shift_gain h x t p hr,shift_gain h x t p le_rfl]

end
end KPZ.ResponseTilt
