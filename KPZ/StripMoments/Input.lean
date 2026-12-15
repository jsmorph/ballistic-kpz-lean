module

public import KPZ.StripMoments.Norm

@[expose] public section

namespace KPZ.Barrier.RealTime

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Set Intervals HeightMoments Response

variable {τ t : ℝ≥0} {n m L : ℕ} {R c e a p q r s : ℝ} {D B : Box}
  {Z : Zone} {ω ν : Sample n} {S U : Set ℤ}

private theorem chance_of_le {V : Timeline → ℝ} (hV : Measurable V)
    (h : p ≤ process.real {ξ | V ξ ≤ r}) {F : Set Timeline}
    (he : ∀ᵐ ξ ∂process, V ξ ≤ r → ξ ∉ F) : process.real F ≤ 1-p := by
  refine le_trans (b := process.real {ξ | V ξ ≤ r}ᶜ) ?_ ?_
  · apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [he] with ξ hξ h hh
    exact hξ hh h
  rw [probReal_compl_eq_one_sub (measurableSet_le hV measurable_const)]
  exact sub_le_sub_left h _

theorem strip_input (hr : r < speed*t) (hS : S.Finite)
    (h : p ≤ process.real {ξ | stripValue D t S U ξ ≤ r}) :
    process.real {ξ | ¬Through D t S U ξ r} ≤ 1-p := by
  apply chance_of_le (measurable_stripValue _ _ _ _) h
  filter_upwards [ordered t,(initial_law t).quasiMeasurePreserving.ae (finite_depth t)]
    with ξ h hd he hf
  rcases (strip_minimum D h hd hS U).1 with hx|⟨l,hl,hx⟩
  · exact hr.not_ge (hx.ge.trans he)
  rw [← (extend_spec (h.monotone D l)).suprema.2] at hx
  exact hf ((show Through D t S U ξ _ from
    ⟨l,hl,under_iff.mpr (h.lub D l).1⟩).mono (hx.ge.trans he))

theorem open_input (hr : r < speed*t) (hS : S.Finite)
    (h : p ≤ process.real {ξ | clipped t S U ξ ≤ r}) :
    process.real {ξ | ¬PassageAt t S U ξ r} ≤ 1-p := by
  apply chance_of_le (measurable_clipped _ _ _) h
  filter_upwards [ordered t,minimum_maximal_cost t] with ξ h hm he hf
  rcases (hm S U hS).1 with hx|⟨D,l,hl,hx⟩
  · exact hr.not_ge (hx.ge.trans he)
  rw [← (extend_spec (h.monotone D l)).suprema.2] at hx
  exact hf ((show PassageAt t S U ξ _ from
    ⟨D,l,hl,under_iff.mpr (h.lub D l).1⟩).mono (hx.ge.trans he))

theorem region_wide (hR : 0 ≤ R) (ht : (t:ℝ) ≤ n) (hr : r < speed*t) :
    ∃ l v : ℤ, region R n = Finset.Icc l v ∧ (l:ℝ)+r ≤ v+2 := by
  refine ⟨_,_,rfl,?_⟩
  have h₁ := Int.ceil_lt_add_one ((0:ℝ)-(R+20)*n)
  have h₂ := Int.lt_floor_add_one ((0:ℝ)+(R+20)*n)
  linarith only [h₁,h₂,hr,mul_le_mul_of_nonneg_left ht speed_pos.le,
    mul_le_mul_of_nonneg_right speed_ten (Nat.cast_nonneg n),Nat.cast_nonneg (α := ℝ) n,
    mul_nonneg hR (Nat.cast_nonneg n)]

theorem band_inclusion (hR : 0 ≤ R) (ht : (t:ℝ) ≤ n) :
    band 0 (R*t) ⊆ band 0 (R*n) ∧ band 0 (R*n) ⊆ region R n := by
  constructor
  · intro x hx
    exact (mem_band).mpr ((mem_band.mp hx).trans (mul_le_mul_of_nonneg_left ht hR))
  intro x hx
  exact (mem_band).mpr ((mem_band.mp hx).trans
    (mul_le_mul_of_nonneg_right (by linarith : R ≤ R+20) (Nat.cast_nonneg _)))

end

end KPZ.Barrier.RealTime
