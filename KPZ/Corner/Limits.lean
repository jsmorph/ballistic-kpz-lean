module

public import Mathlib.MeasureTheory.Integral.Indicator
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

@[expose] public section

namespace KPZ.Corner

open MeasureTheory Filter Topology Set

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem probability_limit_le {A B : ℕ → Set Ω} {a b : ℝ}
    (hA : ∀ n, MeasurableSet (A n)) (hB : ∀ n, MeasurableSet (B n))
    (ha : Tendsto (fun n => P.real (A n)) atTop (𝓝 a))
    (hb : Tendsto (fun n => P.real (B n)) atTop (𝓝 b))
    (he : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∈ A n → ω ∈ B n) : a ≤ b := by
  have h : Tendsto (fun n => P (A n \ B n)) atTop (𝓝 (P ∅)) := by
    apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
      MeasurableSet.empty (fun n => (hA n).diff (hB n))
    filter_upwards [he] with ω hω
    filter_upwards [hω] with n hn
    exact iff_of_false (fun hx => hx.2 (hn hx.1)) (notMem_empty _)
  have hd : Tendsto (fun n => P.real (A n \ B n)) atTop (𝓝 0) := by
    simpa only [Measure.real,Function.comp_def,measure_empty,ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h
  have ht := hd.add hb
  rw [zero_add] at ht
  refine le_of_tendsto_of_tendsto ha ht (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [← measureReal_sdiff_add_inter (hB n)]
  exact add_le_add le_rfl (measureReal_mono inter_subset_right)

theorem cdf_limit {m : ℕ} {F : (Fin m → ℝ) → ℝ} {X : Fin m → Ω → ℝ}
    {Y : (Fin m → ℝ) → ℕ → Fin m → Ω → ℝ} {d : (Fin m → ℝ) → ℕ → Fin m → ℝ}
    (hF : Continuous F) (hm : ∀ i, Measurable (X i)) (hn : ∀ b n i, Measurable (Y b n i))
    (hY : ∀ b i, ∀ᵐ ω ∂P, Tendsto (fun n => Y b n i ω) atTop (𝓝 (X i ω)))
    (hd : ∀ b i, Tendsto (fun n => d b n i) atTop (𝓝 (b i)))
    (hp : ∀ b, Tendsto (fun n => P.real {ω | ∀ i, Y b n i ω ≤ d b n i}) atTop (𝓝 (F b)))
    (b : Fin m → ℝ) : P.real {ω | ∀ i, X i ω ≤ b i} = F b := by
  let A := {ω | ∀ i, X i ω ≤ b i}
  let B := fun c n => {ω | ∀ i, Y c n i ω ≤ d c n i}
  have hA : MeasurableSet A := by
    simp only [A,ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le (hm i) measurable_const
  have hB (c n) : MeasurableSet (B c n) := by
    simp only [B,ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le (hn c n i) measurable_const
  have h₀ : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  apply le_antisymm
  · have h : Tendsto (fun u : ℝ => fun i => b i + u) (𝓝[>] 0) (𝓝 b) :=
      tendsto_pi_nhds.mpr fun i => by simpa using (tendsto_const_nhds (x := b i)).add h₀
    apply ge_of_tendsto ((hF.tendsto b).comp h)
    filter_upwards [self_mem_nhdsWithin] with u hu
    let c := fun i => b i + u
    refine probability_limit_le (A := fun _ => A) (fun _ => hA) (hB c)
      tendsto_const_nhds (hp c) ?_
    filter_upwards [ae_all_iff.mpr (hY c)] with ω hω
    by_cases hx : ω ∈ A
    · have hy : ∀ᶠ n in atTop, ∀ i, Y c n i ω < d c n i :=
        eventually_all.mpr fun i =>
          (hω i).eventually_lt (hd c i) ((hx i).trans_lt (lt_add_of_pos_right _ hu))
      exact hy.mono fun n h _ i => (h i).le
    exact Eventually.of_forall fun _ h => (hx h).elim
  · have h : Tendsto (fun u : ℝ => fun i => b i - u) (𝓝[>] 0) (𝓝 b) :=
      tendsto_pi_nhds.mpr fun i => by simpa using (tendsto_const_nhds (x := b i)).sub h₀
    apply le_of_tendsto ((hF.tendsto b).comp h)
    filter_upwards [self_mem_nhdsWithin] with u hu
    let c := fun i => b i - u
    refine probability_limit_le (B := fun _ => A) (hB c) (fun _ => hA)
      (hp c) tendsto_const_nhds ?_
    filter_upwards [ae_all_iff.mpr (hY c)] with ω hω
    by_cases hx : ω ∈ A
    · exact Eventually.of_forall fun _ _ => hx
    obtain ⟨i,hi⟩ := not_forall.mp hx
    have hy := (hd c i).eventually_lt (hω i) ((sub_lt_self _ hu).trans (not_le.mp hi))
    exact hy.mono fun n h hn => (h.not_ge (hn i)).elim

end KPZ.Corner
