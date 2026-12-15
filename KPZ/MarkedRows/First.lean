module

public import KPZ.Series

@[expose] public section

namespace KPZ.MarkedRows

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real

variable {Ω : Type*} [MeasurableSpace Ω]

theorem select_first (P : ℕ → Ω → Prop) (hm : ∀ n, MeasurableSet {ω | P n ω}) :
    ∃ I : Ω → ℕ, Measurable I ∧ ∀ ω n, P n ω → I ω ≤ n ∧ P (I ω) ω := by
  classical
  let p (ω : Ω) (n : ℕ) := P n ω ∨ ¬∃ j, P j ω
  have he (ω) : ∃ n, p ω n := by
    by_cases h : ∃ j, P j ω
    · exact ⟨h.choose,Or.inl h.choose_spec⟩
    exact ⟨0,Or.inr h⟩
  have hp (n) : MeasurableSet {ω | p ω n} := by
    have h : MeasurableSet {ω | ∃ j, P j ω} := by
      rw [Set.ofPred_exists]
      exact MeasurableSet.iUnion hm
    exact (hm n).union h.compl
  refine ⟨fun ω => Nat.find (he ω),measurable_find he hp,fun ω n h => ?_⟩
  exact ⟨Nat.find_min' (he ω) (Or.inl h),
    (Nat.find_spec (he ω)).resolve_right (not_not.mpr ⟨n,h⟩)⟩

variable {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem mark {K : ℝ} (hK : 0 ≤ K) (P : ℝ → Ω → Prop)
    (hm : ∀ u, MeasurableSet {ω | P u ω})
    (ht : ∀ u : ℝ, 1 ≤ u → μ.real {ω | ¬ P u ω} ≤ K*exp (-u)) :
    ∃ Y : Ω → ℝ, Measurable Y ∧ (∀ ω, 0 ≤ Y ω) ∧
      (∀ u : ℝ, 1 ≤ u → μ.real {ω | u < Y ω} ≤ K*exp 1*exp (-u)) ∧
      ∀ᵐ ω ∂μ, 1 ≤ Y ω ∧ P (Y ω) ω := by
  let Q (k : ℕ) (ω : Ω) := 1 ≤ k ∧ P k ω
  obtain ⟨I,hi,h⟩ := select_first Q
    (fun k => (MeasurableSet.const (1 ≤ k)).inter (hm k))
  refine ⟨fun ω => I ω,(measurable_of_countable (fun k : ℕ => (k:ℝ))).comp hi,fun _ => Nat.cast_nonneg _,?_,?_⟩
  · intro u hu
    have hu' : 1 ≤ ⌊u⌋₊ := Nat.le_floor (by simpa using hu)
    have hl : 1 ≤ (⌊u⌋₊:ℝ) := by exact_mod_cast hu'
    apply le_trans _ ((ht _ hl).trans ?_)
    · refine measureReal_mono ?_
      intro ω hw he
      exact not_lt_of_ge ((Nat.cast_le.mpr (h ω _ ⟨hu',he⟩).1).trans
        (Nat.floor_le (zero_le_one.trans hu))) hw
    rw [mul_assoc,← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_monotone (by linarith [Nat.lt_floor_add_one u])) hK
  have hz : μ.real {ω | ¬ ∃ k, Q k ω} ≤ 0 := by
    have he := tendsto_exp_neg_atTop_nhds_zero.const_mul K
    rw [mul_zero] at he
    apply le_of_tendsto_of_tendsto tendsto_const_nhds
      (he.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    filter_upwards [eventually_ge_atTop 1] with k hk
    refine le_trans ?_ (ht k (by exact_mod_cast hk))
    exact measureReal_mono (fun _ hw he => hw ⟨k,hk,he⟩)
  have hp : ∀ᵐ ω ∂μ, ∃ k, Q k ω := by
    rw [ae_iff,← measureReal_eq_zero_iff]
    exact le_antisymm hz measureReal_nonneg
  filter_upwards [hp] with ω ⟨k,hk⟩
  have he := (h ω k hk).2
  exact ⟨by exact_mod_cast he.1,he.2⟩

end
end KPZ.MarkedRows
