module

public import KPZ.Reference.Joint

@[expose] public section

namespace KPZ.Reference

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem diagonal {X : ℕ → Ω → Points} {Y : Ω → Points}
    (h : ∀ q, TendstoInMeasure μ (fun n w => X n w q) atTop (fun w => Y w q)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ᵐ w ∂μ, Tendsto (fun n => X (k n) w) atTop (𝓝 (Y w)) := by
  obtain ⟨v,hv⟩ := exists_surjective_nat ℚ
  let δ (n : ℕ) : ℝ := 1/(n+1)
  let E (i n k : ℕ) := {w | δ n ≤ dist (X k w (v i)) (Y w (v i))}
  have he (n : ℕ) : ∀ᶠ k in atTop, ∀ i ∈ Set.Iic n,
      μ.real (E i n k) ≤ (1/2 : ℝ)^n := by
    apply (eventually_all_finite (Set.finite_Iic n)).mpr
    intro i _
    exact ((tendstoInMeasure_iff_measureReal_dist.mp (h (v i)) (δ n)
      (by unfold δ; positivity)).eventually_lt_const (by positivity : (0:ℝ) < (1/2:ℝ)^n)).mono
        fun _ h₁ => h₁.le
  obtain ⟨k,hk,hb⟩ := extraction_forall_of_eventually he
  refine ⟨k,hk,?_⟩
  simp only [tendsto_pi_nhds,ae_all_iff]
  intro q
  obtain ⟨i,rfl⟩ := hv q
  have hs : Summable (fun n => μ.real (E i n (k n))) := by
    apply Summable.of_norm_bounded_eventually
      (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop i] with n hn
    rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
    exact hb n i hn
  have ht : ∑' n, μ (E i n (k n)) ≠ ∞ := by
    simpa only [Measure.real_def,ENNReal.ofReal_toReal (measure_ne_top μ _)] using
      hs.tsum_ofReal_ne_top
  filter_upwards [ae_eventually_notMem ht] with w hw
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hw,(tendsto_one_div_add_atTop_nhds_zero_nat
    (𝕜 := ℝ)).eventually_lt_const hε] with n hn he
  exact (lt_of_not_ge hn).trans he

open Profiles KPZDirectedLandscape Intrinsic Drift
open Flat (readLine readLine_embedding)

variable {σ : LineLaw} {Q : FieldLaw} {τ : Time} {p : ℝ}

theorem joint_of_coordinates {u : ℕ → Ω → State} {v : Ω → Pair}
    {κ : ℕ → ℕ} (hκ : Tendsto κ atTop atTop)
    (hm : ∀ n, Measurable (u n))
    (hu : ∀ᶠ n in atTop, MeasurePreserving (u n) μ (process (rate p (κ n))))
    (hv : MeasurePreserving v μ (σ.prod Q : Measure Pair))
    (hi : ∀ᵐ w ∂μ, Tendsto (fun n => (observe τ.val (κ n) (u n w)).1) atTop
      (𝓝 (limitPair τ p (v w)).1))
    (ho : ∀ q, TendstoInMeasure μ (fun n w => (observe τ.val (κ n) (u n w)).2 q)
      atTop (fun w => (limitPair τ p (v w)).2 q)) :
    Joint σ Q τ p := by
  refine ⟨κ,hκ,fun n => (measurable_observe _ _).aemeasurable,
    (measurable_limitPair _ _).aemeasurable,?_⟩
  apply tendsto_of_subseq_tendsto
  intro a ha
  obtain ⟨k,hk,ht⟩ := diagonal (X := fun n w => (observe τ.val (κ (a n)) (u (a n) w)).2)
    (Y := fun w => (limitPair τ p (v w)).2) (μ := μ) (fun q => (ho q).comp ha)
  refine ⟨k,?_⟩
  have hb := ha.comp hk.tendsto_atTop
  have he := tendstoInDistribution_of_ae_tendsto (l := atTop) (μ' := μ)
    (fun n => ((measurable_observe τ.val (κ (a (k n)))).comp (hm _)).aemeasurable)
    (((measurable_limitPair τ p).comp hv.measurable).aemeasurable)
    (by filter_upwards [hi,ht] with w hw hz using (hw.comp hb).prodMk_nhds hz)
  have hl := he.tendsto
  simp only [← Measure.map_map (measurable_limitPair τ p) hv.measurable,hv.map_eq] at hl
  refine hl.congr' ?_
  filter_upwards [hb.eventually hu] with n hn
  apply Subtype.ext
  exact (Measure.map_map (measurable_observe _ _) hn.measurable).symm.trans
    (congrArg (Measure.map _) hn.map_eq)

end
end KPZ.Reference
