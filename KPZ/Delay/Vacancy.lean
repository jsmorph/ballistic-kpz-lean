module

public import KPZ.Delay.Reserve
public import KPZ.GridIndep
public import KPZ.PassageTail
public import KPZ.Vertical
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace KPZ.Delay

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real

variable {M H L k : ℕ} {j : ℤ} {B : Box} {r : History}

theorem shell_empty (j : ℤ) (k : ℕ) :
    (clocks 1).real {ω | ω (shell j k) ∈ ({[]} : Set History)} = exp (-2) := by
  rw [show {ω : Slice | ω (shell j k) ∈ ({[]} : Set History)} =
        (fun ω : Slice => ω (shell j k)) ⁻¹' {[]} from rfl,
    (clocks_in 1 _).measureReal_preimage (measurableSet_singleton _).nullMeasurableSet,
    Measure.real,history_atom _ (by simp),weight]
  have hc : (shell j k).card = 2 := by
    rw [shell,Finset.card_insert_of_notMem (by rw [Finset.mem_singleton]; omega)]
    simp
  simp [hc]
  exact (exp_pos _).le

theorem clear_iff : Clear j k r ↔ restrict (shell j k) r = [] := by
  simp only [Clear,restrict,List.filter_eq_nil_iff,decide_eq_true_eq]
  exact ⟨fun h x hx he => h x he hx,fun h x he hx => h x hx he⟩

theorem shell_none (hB : ∀ k < H, shell j k ⊆ B) :
    (historyLaw B 1).real {r | ∀ k < H, ¬ Clear j k r} ≤ exp (-exp (-2)*H) := by
  have h := independent_misses (clocks_iIndep (shell j) (shell_pairwise j) 1)
    (fun k => measurable_pi_apply _) (fun _ => {[]}) (fun _ => measurableSet_singleton _)
    (Finset.range H)
  simp_rw [shell_empty] at h
  rw [Finset.prod_const,Finset.card_range] at h
  rw [← (clocks_in 1 B).measureReal_preimage MeasurableSet.of_discrete.nullMeasurableSet]
  have he : (fun ω : Slice => ω B) ⁻¹' {r | ∀ k < H, ¬ Clear j k r} =ᵐ[clocks 1]
      {ω | ∀ k ∈ Finset.range H, ω (shell j k) ∉ ({[]} : Set History)} := by
    filter_upwards [clocks_consistent 1] with ω hω
    simp only [Set.mem_preimage,Set.mem_ofPred_eq,Finset.mem_range,Set.mem_singleton_iff,clear_iff]
    exact forall_congr' fun k => forall_congr' fun hk => by rw [hω _ _ (hB k hk)]
  rw [Measure.real,measure_congr he,← Measure.real,h,mul_comm,exp_nat_mul]
  apply pow_le_pow_left₀ (sub_nonneg.mpr (exp_le_one_iff.mpr (by norm_num)))
  linarith only [add_one_le_exp (-exp (-2))]

theorem length_bound (B : Box) (L : ℕ) :
    (historyLaw B 1).real {r | L < r.length} ≤ exp (2*B.card-L) := by
  let F := fun r : History => exp (r.length:ℝ)
  have h : ∫⁻ r, ENNReal.ofReal (F r) ∂historyLaw B 1 ≤ ENNReal.ofReal (exp (2*B.card)) := by
    have hs (r : History) : ∑ i ∈ B, F (r ++ [i]) ≤ (3*B.card) * F r := by
      simp only [F,List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one,exp_add,
        Finset.sum_const,nsmul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_left exp_one_lt_three.le
        (show 0 ≤ (B.card:ℝ) * exp (r.length:ℝ) by positivity)]
    simpa only [NNReal.coe_one,mul_one,F,List.length_nil,Nat.cast_zero,exp_zero,
      show (3:ℝ)*B.card-B.card=2*B.card by ring] using
      history_growth (F := F) (v := 3*(B.card:ℝ)) (fun _ => (exp_pos _).le) (by positivity) hs 1
  apply (le_trans (measureReal_mono (s₂ := {r | ENNReal.ofReal (exp L) ≤ ENNReal.ofReal (F r)})
    (fun r h => ENNReal.ofReal_le_ofReal (exp_monotone (Nat.cast_le.mpr (Nat.le_of_lt h))))))
  rw [Measure.real,← ENNReal.toReal_ofReal (exp_pos (2*B.card-L)).le]
  apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
  rw [exp_sub,ENNReal.ofReal_div_of_pos (exp_pos _)]
  exact (meas_ge_le_lintegral_div Measurable.of_discrete.aemeasurable
    (ENNReal.ofReal_pos.mpr (exp_pos _)).ne' ENNReal.ofReal_ne_top).trans
      (ENNReal.div_le_div_right h _)

end
end KPZ.Delay
