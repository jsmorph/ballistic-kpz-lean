module

public import KPZ.RealMotion.Master

@[expose] public section

namespace KPZ.RealMotion

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Intervals Calibration Fields Comparison.Endpoint Comparison.Shape Comparison.Motion

variable {a b c d e u v r z x y q p ε η δ A B M D H C R : ℝ} {t h n : ℝ≥0}
  {i j k o : ℤ} {ω : Slice} {ρ : Timeline} {S : Set ℝ}

private theorem measurable_estimate (q ε : ℝ) (t : ℝ≥0) (L E : ℝ) (i o : ℤ) :
    MeasurableSet {ω | Estimate q ε t L E i o ω} := by
  have hl : MeasurableSet {ω | passageScore i o ω ≠ ⊥} := (measurable_unreachable i o).compl
  have h₁ := measurableSet_le
    (measurable_const (a := (1-ε)*bill q t ((o:ℝ)-i))) ((measurable_Q0 t i o).add_const E)
  have h₂ := measurableSet_le (measurable_Q0 t i o)
    (measurable_const (a := (1+ε)*bill q t ((o:ℝ)-i) + E))
  have hh := MeasurableSet.const (α := Slice) (m := inferInstance) (|(o:ℝ)-i| ≤ q*t)
  have h := (MeasurableSet.imp hl h₁).inter ((hh.imp h₂).inter
    (hh.imp ((MeasurableSet.const (L ≤ t)).imp hl)))
  convert h using 1
  symm
  ext ω
  exact ⟨fun ⟨ha,hb,hc⟩ => ⟨ha,hb,hc⟩,fun ⟨ha,hb,hc⟩ => ⟨ha,hb,hc⟩⟩

private def smallWeight (n : ℝ≥0) (a d : ℝ) (i o : ℤ) (r : ℝ) :=
  min (Comparison.Shape.weight n (spanScale a d) i r)
    (Comparison.Shape.weight n (spanScale a d) o r)

private theorem test_iff (hC : 1 ≤ C) (hp : 1 ≤ p) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    Master q ε C p S n r ρ ↔
    ∀ a ∈ S, ∀ d ∈ S, -(n:ℝ) ≤ a → a < d → d ≤ n → ∀ i o : ℤ,
      Estimate q ε (duration a d) (C*smallWeight n a d i o r)
        (C*smallWeight n a d i o r ^ p*beta (spanScale a d)) i o (ρ (a,d)) := by
  constructor
  · exact fun h a ha d hd hl had hu i o => h ha hd hl had hu i o _ (min_le_iff.mp le_rfl)
  intro h a d ha hd hl had hu i o R hR
  have hw : smallWeight n a d i o r ≤ R := min_le_iff.mpr hR
  have hw' : 0 ≤ smallWeight n a d i o r := by
    have h₁ := zero_lt_one.trans_le hn
    exact (zero_le_one.trans hr).trans (le_min (weight_ge h₁ _ _ _) (weight_ge h₁ _ _ _))
  apply (h a ha d hd hl had hu i o).mono (mul_le_mul_of_nonneg_left hw (zero_le_one.trans hC))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (rpow_le_rpow hw' hw (zero_le_one.trans hp)) (zero_le_one.trans hC)) (beta_pos _).le

theorem measurable_master (q ε : ℝ) (hS : S.Countable) (hC : 1 ≤ C)
    (hp : 1 ≤ p) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    MeasurableSet {ρ | Master q ε C p S n r ρ} := by
  simp only [test_iff hC hp hn hr,Set.ofPred_forall]
  apply MeasurableSet.biInter hS
  intro a _
  apply MeasurableSet.biInter hS
  intro d _
  refine MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun i => MeasurableSet.iInter fun o => ?_
  exact (measurable_estimate _ _ _ _ _ _ _).preimage (measurable_pi_apply _)

end
end KPZ.RealMotion
