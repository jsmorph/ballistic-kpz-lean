module

public import KPZ.Calibration.LocalKernel

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real

variable {Ω : Type*}

def fee (p : ℕ) (B : ℕ → Set Ω) (N : ℕ) (ω : Ω) : ℝ :=
  1 + ∑ n ∈ Finset.range N, (B n).indicator (fun _ => ((n : ℝ)+2)^p) ω

private theorem charge_nonneg (p : ℕ) (B : ℕ → Set Ω) (n : ℕ) (ω : Ω) :
    0 ≤ (B n).indicator (fun _ => ((n : ℝ)+2)^p) ω :=
  Set.indicator_nonneg (fun _ _ => by positivity) _

theorem fee_one (p : ℕ) (B : ℕ → Set Ω) (N : ℕ) (ω : Ω) :
    1 ≤ fee p B N ω :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun n _ => charge_nonneg p B n ω)

theorem fee_bad (p : ℕ) {B : ℕ → Set Ω} {n N : ℕ} {ω : Ω}
    (hn : n < N) (hb : ω ∈ B n) : ((n : ℝ)+2)^p ≤ fee p B N ω := by
  have h := Finset.single_le_sum (f := fun j : ℕ =>
      (B j).indicator (fun _ => ((j : ℝ)+2)^p) ω)
    (fun j _ => charge_nonneg p B j ω) (Finset.mem_range.mpr hn)
  rw [Set.indicator_of_mem hb] at h
  exact h.trans (le_add_of_nonneg_left zero_le_one)

theorem fee_good (p : ℕ) {B : ℕ → Set Ω} {N : ℕ} {ω : Ω}
    (h : ∃ n < N, ω ∉ B n) :
    ∃ n < N, ω ∉ B n ∧ ((n : ℝ)+1)^p ≤ fee p B N ω := by
  classical
  obtain ⟨hn,hw⟩ := Nat.find_spec h
  refine ⟨_,hn,hw,?_⟩
  cases he : Nat.find h with
  | zero => simpa using fee_one p B N ω
  | succ n =>
    have hn' : n < Nat.find h := by omega
    have hB : ω ∈ B n := by
      by_contra hbad
      exact Nat.find_min h hn' ⟨hn'.trans hn,hbad⟩
    simpa [add_assoc,one_add_one_eq_two] using fee_bad p (hn'.trans hn) hB

def weight (p n : ℕ) : ℝ := ((n : ℝ)+2)^p * exp (-((n : ℝ)+1))

theorem weight_nonneg (p n : ℕ) : 0 ≤ weight p n := by
  unfold weight
  positivity

theorem weight_summable (p : ℕ) : Summable (weight p) := by
  have h := (summable_nat_add_iff 2).mpr (summable_pow_mul_exp_neg_nat_mul p one_pos)
  apply (h.mul_right (exp 1)).congr
  intro n
  simp only [weight,Nat.cast_add,Nat.cast_ofNat,mul_assoc,← exp_add]
  ring_nf

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem fee_mean (p : ℕ) {B : ℕ → Set Ω} {C : ℝ} (hC : 0 ≤ C) {N : ℕ}
    (hm : ∀ n, MeasurableSet (B n))
    (ht : ∀ n < N, μ.real (B n) ≤ C * exp (-((n : ℝ)+1))) :
    Integrable (fee p B N) μ ∧
      (∫ ω, fee p B N ω ∂μ) ≤ 1 + C * ∑' n, weight p n := by
  let f := fun n : ℕ => (B n).indicator (fun _ => ((n : ℝ)+2)^p)
  have hi : ∀ n ∈ Finset.range N, Integrable (f n) μ :=
    fun n _ => (integrable_const _).indicator (hm n)
  have hs := integrable_finsetSum _ hi
  refine ⟨(integrable_const _).add hs,?_⟩
  change (∫ ω, 1 + ∑ n ∈ Finset.range N, f n ω ∂μ) ≤ _
  rw [integral_add (integrable_const _) hs, integral_const, probReal_univ,one_smul,
    integral_finsetSum _ hi]
  apply add_le_add le_rfl
  apply le_trans _ (mul_le_mul_of_nonneg_left
    ((weight_summable p).sum_le_tsum (Finset.range N) (fun n _ => weight_nonneg p n)) hC)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  unfold f
  rw [integral_indicator_const _ (hm n),smul_eq_mul,weight]
  exact (mul_le_mul_of_nonneg_right (ht n (Finset.mem_range.mp hn)) (by positivity)).trans_eq
    (by ring)

end
end KPZ.Fields
