module

public import KPZ.RoadUpper.Likely

@[expose] public section

namespace KPZ.RoadUpper

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real PressureBlocks PressureBlocks.Dyad Barrier
open scoped Witness

variable {α r s t p q : ℝ} {i j n h H R : ℕ} {x y z : ℤ} {ω : Sample n} {D : Box}

variable {z₀ q₀ C W : ℝ} {S U : Set ℤ}

theorem radius_mono (A : Setup α) : Monotone (Dyad.radius α) := by
  intro i j hij
  have hh := price_anti (A.half.trans (by norm_num)) hij
  have he := (div_le_div_iff₀ (price_pos _ _) (price_pos _ _)).mp
    (width_ratio (price_pos α j) hh)
  change angle α i*(amplitude α j/2^j) ≤ angle α j*(amplitude α i/2^i) at he
  rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)] at he
  apply le_of_mul_le_mul_left _ (amplitude_pos α i)
  unfold Dyad.radius
  linarith only [he,mul_le_mul_of_nonneg_right (amplitude_mono A.alpha.le hij)
    (show 0 ≤ 2^i*angle α i from (Dyad.radius_pos _ _).le)]

theorem split_short (h : Short S (2*W)) :
    ∃ A B : Set ℤ, S ⊆ A ∪ B ∧ Short A W ∧ Short B W := by
  obtain ⟨a,ha⟩ := h
  let A := {x ∈ S | (x:ℝ) ≤ a+W}
  let B := {x ∈ S | a+W ≤ (x:ℝ)}
  refine ⟨A,B,?_,⟨a,fun x hx => ⟨(ha x hx.1).1,hx.2⟩⟩,⌈a+W⌉,?_⟩
  · intro x hx
    exact (le_total (x:ℝ) (a+W)).imp (fun h => ⟨hx,h⟩) (fun h => ⟨hx,h⟩)
  intro x hx
  exact ⟨Int.cast_le.mpr (Int.ceil_le.mpr hx.2),
    by linarith only [(ha x hx.1).2,Int.le_ceil ((a:ℝ)+W)]⟩

theorem weight_union {A B : Set ℤ} (h : S ⊆ A ∪ B) (D : Box) (n : ℕ) (z₀ : ℝ) (U : Set ℤ) :
    meanFree D n z₀ S U ≤ meanFree D n z₀ A U + meanFree D n z₀ B U := by
  unfold meanFree
  rw [← lintegral_add_left Measurable.of_discrete]
  apply lintegral_mono
  intro r
  apply free_le
  rintro m k ⟨t,ht,hh,x,hx,y,hy,hl⟩
  rcases h hx with ha|hb
  · exact le_trans (Visit.weight ⟨t,ht,hh,x,ha,y,hy,hl⟩ z₀) (le_add_of_nonneg_right zero_le)
  exact le_trans (Visit.weight ⟨t,ht,hh,x,hb,y,hy,hl⟩ z₀) (le_add_of_nonneg_left zero_le)

theorem double_factor (C : ℝ) : factor C + factor C ≤ factor (C+1) := by
  unfold factor
  rw [← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le,exp_add]
  apply ENNReal.ofReal_le_ofReal
  linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp 1) (exp_pos C).le]

theorem wide (h : ∀ S, Short S W → meanFree D n z₀ S U ≤ factor C)
    (hs : Short S (2^j*W)) : meanFree D n z₀ S U ≤ factor (C+j) := by
  induction j generalizing S with
  | zero => simpa using h S (by simpa using hs)
  | succ j ih =>
    rw [pow_succ',mul_assoc] at hs
    obtain ⟨A,B,hs,ha,hb⟩ := split_short hs
    rw [Nat.cast_succ,← add_assoc]
    exact (weight_union hs D n z₀ U).trans
      ((add_le_add (ih ha) (ih hb)).trans (double_factor _))

theorem diluted (hz : 0 < z₀) (hc : 0 ≤ C) (hq : z₀*(C+1) ≤ q₀)
    (h : meanFree D n q₀ S U ≤ factor C) :
    meanFree D n z₀ S U ≤ factor 2 := by
  apply le_trans (b := ∫⁻ r, factor 1 + factor (-C)*PressureBlocks.free q₀ S U r ∂law D n)
  · apply lintegral_mono
    intro r
    apply free_le
    intro m k hv
    by_cases he : z₀*(k-speed*m) ≤ 1
    · exact (factor_mono he).trans (le_add_of_nonneg_right zero_le)
    have hm : 1 ≤ z₀*(k-speed*m) := le_of_not_ge he
    have ht : 0 ≤ (k:ℝ)-speed*m := nonneg_of_mul_nonneg_right
      (zero_le_one.trans hm) hz
    apply le_trans _ (le_add_of_nonneg_left zero_le)
    apply le_trans _ (mul_le_mul_right (hv.weight q₀) _)
    rw [gain,gain,← factor_add]
    exact factor_mono (by linarith only [mul_le_mul_of_nonneg_left hm hc,
      mul_le_mul_of_nonneg_right hq ht])
  rw [lintegral_add_left Measurable.of_discrete,lintegral_const,measure_univ,mul_one,
    lintegral_const_mul _ Measurable.of_discrete]
  apply (add_le_add_right (mul_le_mul_right h (factor (-C))) (factor 1)).trans
  rw [← factor_add,neg_add_cancel]
  apply le_trans _ (show factor 1+factor 1 ≤ factor 2 by simpa only [one_add_one_eq_two] using double_factor 1)
  exact add_le_add_right (factor_mono zero_le_one) _

end
end KPZ.RoadUpper
