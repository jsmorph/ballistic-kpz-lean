module

public import KPZ.EnvelopeBoxes.Uniform

@[expose] public section

namespace KPZ.EnvelopeBoxes

open MeasureTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Barrier PressureBlocks BoxBounds Intervals
noncomputable section

variable {t : ℝ≥0} {m D u s a : ℝ} {x y : ℤ}

open ClockPath
variable {T L : ℝ} {w : ℝ → Slice} {B : Box}

theorem clear (hT : 0 ≤ T) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {t : ℝ≥0} {a s : ℝ}, Admissible t a → 0 ≤ s →
      ∀ B : Box, Short B (D*widthAt t a) →
      process.real {ξ | ¬AllReach T t a s B (clocksAt ξ)} ≤ C*exp (-(t:ℝ)/512) := by
  obtain ⟨R,hR⟩ := eventually_atTop.mp ((travel hD hT).and (eventually_ge_atTop 8))
  refine ⟨exp ((R:ℝ)/512),exp_pos _,?_⟩
  intro t a s ha hs B hB
  rcases le_total R t with ht|ht
  · obtain ⟨h,h₁⟩ := hR t ht
    have h₁' : 8 ≤ (t:ℝ) := by exact_mod_cast h₁
    refine le_trans ?_ (le_mul_of_one_le_left (exp_pos _).le (one_le_exp (by positivity)))
    exact (h _ _ ha hs _ hB).eventually (ClockPath.regular_history.mono
      fun _ hw h => Travel.real h hw h₁')
  apply measureReal_le_one.trans
  rw [← exp_add]
  exact one_le_exp (by linarith only [NNReal.coe_le_coe.mpr ht])

theorem Budget.restrict (h : Budget (max T 2) t a s B w L) : Budget T t a s B w L := by
  classical
  have hs : Finset.range (⌊T*t⌋₊+1) ⊆ Finset.range (⌊max T 2*t⌋₊+1) :=
    Finset.range_mono (Nat.succ_le_succ (Nat.floor_mono
      (mul_le_mul_of_nonneg_right (le_max_left _ _) t.coe_nonneg)))
  intro i hi
  apply h
  rcases Finset.mem_insert.mp hi with rfl|hi
  · exact Finset.mem_insert_self _ _
  obtain ⟨hj,hn⟩ := Finset.mem_filter.mp hi
  obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hj
  obtain ⟨h₃,h₄⟩ := Finset.mem_product.mp h₁
  exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hs h₃,hs h₄⟩,h₂⟩,hn⟩)

theorem maximum_tail (T D : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {t : ℝ≥0} {a s : ℝ}, Admissible t a → 0 ≤ s →
      ∀ B : Box, Short B (D*widthAt t a) → ∀ u : ℝ, 1 ≤ u →
      process.real {ξ | C*u*a < maximum T t a s B ξ} ≤ exp (-u) := by
  obtain ⟨K,U,hK,hU,h⟩ := budget (le_max_right T 2) (le_max_right D 1)
  refine ⟨K*U + 16*speed,le_add_of_le_of_nonneg
    (one_le_mul_of_one_le_of_one_le hK hU) (by have := speed_pos;positivity),?_⟩
  intro t a s ha hs B hB u hu
  have hB' : Short B (max D 1*widthAt t a) := by
    obtain ⟨z,hz⟩ := hB
    exact ⟨z,fun x hx => ⟨(hz _ hx).1,(hz _ hx).2.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (le_max_left _ _) ha.width_pos.le))⟩⟩
  have he := h ha hs (le_mul_of_one_le_right (zero_le_one.trans hU) hu) B hB'
  have hl : exp (-(U*u)) ≤ exp (-u) :=
    exp_monotone (neg_le_neg (le_mul_of_one_le_left (zero_le_one.trans hu) hU))
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (he.trans hl)
  intro ξ hξ hh
  have hle : maximum T t a s B ξ ≤ K*(U*u)*a + 16*speed :=
    add_le_add (Finset.sup'_le_iff _ _ |>.mpr (Budget.restrict hh)) le_rfl
  exact (not_le.mpr hξ) (hle.trans (by
    linarith only [mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hu ha.one) speed_pos.le]))

theorem simultaneous (T D : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {t : ℝ≥0} {a s : ℝ}, Admissible t a → 0 ≤ s →
      ∀ B : Box, Short B (D*widthAt t a) → ∀ u : ℝ, 1 ≤ u →
      process.real {ξ | ¬AllBound T t a s B (clocksAt ξ) (C*u*a)} ≤ exp (-u) := by
  obtain ⟨K,hK,h⟩ := maximum_tail T D
  refine ⟨K,hK,?_⟩
  intro t a s ha hs B hB u hu
  apply le_trans _ (h ha hs B hB u hu)
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [maximal_cost T t a s B] with ξ hξ he
  exact lt_of_not_ge fun h => he fun a b x y hp => (hξ a b x y hp).trans h

theorem exponential (T D : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {t : ℝ≥0} {a s : ℝ}, Admissible t a → 0 ≤ s →
      ∀ B : Box, Short B (D*widthAt t a) →
      Integrable (fun ξ => exp (c/a*maximum T t a s B ξ)) process ∧
      (∫ ξ, exp (c/a*maximum T t a s B ξ) ∂process) ≤ C := by
  obtain ⟨K,hK,h⟩ := maximum_tail T D
  have hK' := zero_lt_one.trans_le hK
  obtain ⟨C,hC,hc⟩ := EndpointMoments.exponential_of_tail zero_lt_one zero_lt_one
  let c := 1/(4*K)
  have h₁ : 0 < c := by unfold c; positivity
  refine ⟨c,C,h₁,hC,?_⟩
  intro t a s ha hs B hB
  have hd := measurable_maximum T t a hs B
  have ht : 1 ≤ (t:ℝ) := by exact_mod_cast ha.base
  have hp := div_pos h₁ ha.pos
  have hi : Integrable (fun ξ => exp (c/a*maximum T t a s B ξ)) process := by
    apply (integrable_const (exp (c/a*(speed*(2*t+16))))).mono'
      (measurable_const.mul hd).exp.aestronglyMeasurable
    filter_upwards with ξ
    rw [norm_of_nonneg (exp_pos _).le]
    exact exp_monotone (mul_le_mul_of_nonneg_left (maximum_cap ht _ _ _ _ ξ) hp.le)
  refine ⟨hi,hc (K*a) (c/a) (mul_pos hK' ha.pos) hp ?_ _ hd hi ?_⟩
  · have ha' := ha.pos
    unfold c
    exact le_of_eq (by field_simp)
  intro u hu
  rw [← mul_assoc,mul_comm u,neg_one_mul,one_mul]
  exact h ha hs B hB u hu

end
end KPZ.EnvelopeBoxes
