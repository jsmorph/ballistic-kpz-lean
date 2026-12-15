module

public import KPZ.Reference.Window

@[expose] public section

namespace KPZ.Reference

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X Y : ℕ → Ω → ℝ} {Z : Ω → ℝ}

def BoundedMean (μ : Measure Ω) (Y : ℕ → Ω → ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, Integrable (Y n) μ ∧
    (0 ≤ᵐ[μ] Y n) ∧ (∫ w, Y n w ∂μ) ≤ C

omit [IsProbabilityMeasure μ] in
theorem BoundedMean.add {U : ℕ → Ω → ℝ} (h : BoundedMean μ Y) (h' : BoundedMean μ U) :
    BoundedMean μ (fun n w => Y n w + U n w) := by
  obtain ⟨A,hA,ha⟩ := h
  obtain ⟨B,hB,hb⟩ := h'
  refine ⟨A+B,add_pos hA hB,?_⟩
  filter_upwards [ha,hb] with n hn hm
  exact ⟨hn.1.add hm.1,hn.2.1.and hm.2.1 |>.mono fun _ h => add_nonneg h.1 h.2,
    (integral_add hn.1 hm.1).trans_le (add_le_add hn.2.2 hm.2.2)⟩

omit [IsProbabilityMeasure μ] in
theorem BoundedMean.comp (h : BoundedMean μ Y) {κ : ℕ → ℕ} (hκ : Tendsto κ atTop atTop) :
    BoundedMean μ (fun n => Y (κ n)) := by
  obtain ⟨C,hC,he⟩ := h
  exact ⟨C,hC,hκ.eventually he⟩

theorem BoundedMean.convergence (hb : BoundedMean μ Y)
    (hx : ∀ n, Measurable (X n)) (hy : ∀ n, Measurable (Y n)) (hz : Measurable Z)
    (h : ∀ᵐ w ∂μ, ∀ M ε : ℝ, 0 < ε → ∀ᶠ n in atTop, Y n w ≤ M →
      dist (X n w) (Z w) < ε) :
    TendstoInMeasure μ X atTop Z := by
  obtain ⟨C,hC,hu⟩ := hb
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall
    (fun _ => hb.trans_le measureReal_nonneg),?_⟩
  intro δ hδ
  let M := 2*C/δ
  have hM : 0 < M := by unfold M; positivity
  let V (n : ℕ) (w : Ω) := if Y n w ≤ M then X n w else Z w
  have hm (n : ℕ) : Measurable (V n) :=
    Measurable.ite (measurableSet_le (hy n) measurable_const) (hx n) hz
  have ht : TendstoInMeasure μ V atTop Z := by
    apply tendstoInMeasure_of_tendsto_ae (fun n => (hm n).aestronglyMeasurable)
    filter_upwards [h] with w hw
    rw [Metric.tendsto_nhds]
    intro r hr
    filter_upwards [hw M r hr] with n hn
    unfold V
    split
    · exact hn ‹_›
    simpa using hr
  filter_upwards [hu,((tendstoInMeasure_iff_measureReal_dist.mp ht) ε hε).eventually_lt_const
    (half_pos hδ)] with n hn he
  have ha := (mul_meas_ge_le_integral_of_nonneg hn.2.1 hn.1 M).trans hn.2.2
  have hd : μ.real {w | M ≤ Y n w} ≤ δ/2 := by
    apply le_of_mul_le_mul_left _ hM
    exact ha.trans_eq (by unfold M; field_simp)
  apply lt_of_le_of_lt _ (show μ.real {w | M ≤ Y n w} +
      μ.real {w | ε ≤ dist (V n w) (Z w)} < δ by linarith)
  apply le_trans _ (measureReal_union_le _ _)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro w hw
  by_cases hy : M ≤ Y n w
  · exact Or.inl hy
  exact Or.inr (by simpa only [Set.mem_ofPred_eq,V,ite_eq_left (le_of_not_ge hy)] using hw)

end
end KPZ.Reference
