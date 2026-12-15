module

public import KPZ.Gain.Translations

@[expose] public section

namespace KPZ.Gain

open MeasureTheory ProbabilityTheory Filter Real
open scoped ENNReal
noncomputable section
open scoped NNReal BigOperators
open Calibration Fields Intervals Comparison.Endpoint

variable {s t : ℝ≥0} {x y : ℤ} {M n i : ℕ} {A r C p : ℝ}

theorem translation_tail {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ s t : ℝ≥0, 1 ≤ s → 0 < t → ∀ i : ℕ,
      (clocks t).real {ω | translated s t i ω + A < translated s t (i+1) ω} ≤ ε := by
  obtain ⟨C,p,hC,hp,h⟩ := estimates.increments le_rfl
  obtain ⟨r,hr,he⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((tendsto_const_nhds (x := C)).mul tendsto_exp_neg_atTop_nhds_zero
      |>.eventually (gt_mem_nhds (by simpa using hε : C * 0 < ε)))).exists
  have hr' := zero_lt_one.trans_le hr
  refine ⟨C*r^p,by positivity,fun s t hs ht i => ?_⟩
  have ht₀ := NNReal.coe_pos.mpr ht
  have hs₀ := zero_lt_one.trans_le hs
  have hd : duration 0 (t:ℝ) = t := by simp [duration]
  have hx (x : ℤ) : OnScale 1 0 t x x := by
    simp [OnScale,hd,(spatialWidth_pos ht).le]
  have hi := column_step hs₀ i
  have hb := h r hr s hs 0 t 0 t ht₀ ht₀ (by simp) (by simp) _ _ _ _
    (hx (column s (i+1))) (hx (column s i)) hi hi
  simp only [passage, hd] at hb
  have hm := clock_law 0 (t:ℝ)
  rw [hd] at hm
  rw [← hm.measureReal_preimage (s := {ω | translated s t i ω + C*r^p <
      translated s t (i+1) ω}) (MeasurableSet.nullMeasurableSet (measurableSet_lt
        ((measurable_translated _ _ _).add measurable_const) (measurable_translated _ _ _)))]
  refine le_trans ?_ (hb.trans he.le)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ρ hρ
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, translated] at hρ ⊢
  have h' := (lt_div_iff₀ (beta_pos _)).mp hρ
  rw [add_mul, div_mul_cancel₀ _ (beta_pos _).ne'] at h'
  apply lt_of_lt_of_le _ (le_abs_self _)
  linarith only [h']

theorem shifted_rare {ε : ℝ} (hε : 0 < ε) (M : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ s t : ℝ≥0, 1 ≤ s → 0 < t →
      (clocks t).real {ω | ∃ i : Fin M,
        translated s t i ω + A < translated s t (i.val+1) ω} ≤ ε := by
  obtain ⟨A,hA,h⟩ := translation_tail (show 0 < ε/((M:ℝ)+1) by positivity)
  refine ⟨A,hA,fun s t hs ht => ?_⟩
  let E (i : Fin M) := {ω | translated s t i ω + A < translated s t (i.val+1) ω}
  have he : {ω | ∃ i : Fin M, ω ∈ E i} ⊆ ⋃ i ∈ Finset.univ, E i := by
    rintro ω ⟨i,hi⟩
    exact Set.mem_iUnion₂.mpr ⟨i,Finset.mem_univ _,hi⟩
  refine (measureReal_mono he (measure_ne_top _ _)).trans ?_
  refine (measureReal_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum fun (i : Fin M) _ => h s t hs ht i).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc,
    div_le_iff₀ (by positivity)]
  linarith only [hε]

end
end KPZ.Gain
