module

public import KPZ.Lattice.Selections
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace KPZ.Lattice

open MeasureTheory Penalty Real
noncomputable section

variable {a q p : ℝ}

theorem geometric_cut (x : ℝ) (hq : 0 ≤ q) (hu : q ≤ 1/4)
    (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (hf' : ∀ i, f i ≤ 1)
    (he : ∀ i, f i ≤ exp x * q^(i+1)) (n : ℕ) :
    ∑ i ∈ Finset.range n, f i ≤ (⌊x⌋₊:ℝ) + 4*q := by
  let m := ⌊x⌋₊
  have hE : exp x ≤ 3^(m+1) := by
    apply (exp_le_exp.mpr (Nat.lt_floor_add_one x).le).trans
    rw [show (⌊x⌋₊:ℝ)+1 = ((m+1:ℕ):ℝ)*1 by simp [m],exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9]) _
  have h (j : ℕ) : f (m+j) ≤ 3*q*(1/4)^j := by
    apply (he _).trans
    apply (mul_le_mul_of_nonneg_right hE (pow_nonneg hq _)).trans
    rw [show m+j+1=m+1+j by omega,pow_add q,← mul_assoc,← mul_pow,pow_succ]
    have hp := pow_le_pow_left₀ hq hu j
    exact mul_le_mul ((mul_le_of_le_one_left (by positivity) (pow_le_one₀
      (by positivity) (show 3*q ≤ 1 by linarith)))) hp (by positivity) (by positivity)
  apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono
    (Nat.le_add_left n m)) (fun i _ _ => hf i)).trans
  rw [Finset.sum_range_add]
  apply add_le_add
  · simpa [m] using Finset.sum_le_sum (s := Finset.range m) (fun i _ => hf' i)
  apply (Finset.sum_le_sum (fun i _ => h i)).trans
  rw [← Finset.mul_sum]
  have ht := hasSum_geometric_of_lt_one (r := (1/4:ℝ)) (by norm_num) (by norm_num)
  have hs := ht.summable.sum_le_tsum (Finset.range n) (fun _ _ => by positivity)
  rw [ht.tsum_eq] at hs
  apply (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 3*q)).trans
  exact le_of_eq (by ring)

theorem sparse_budget (hp : 0 ≤ p) (hs : 6*√p ≤ 1) (L : ℕ) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ p*(3/a)^2 ≤ 1/4 ∧
      (⌊a*L⌋₊:ℝ) + 4*(p*(3/a)^2) ≤ 12*(L+1)*√p := by
  let a := max (6*√p) (1/((L:ℝ)+1))
  have ha : 0 < a := by unfold a; positivity
  have hv : 1/((L:ℝ)+1) ≤ a := le_max_right _ _
  have hu : a ≤ 1 := max_le hs (div_le_self (by norm_num) (by simp))
  have h₁ : (3*√p)/a ≤ 1/2 := (div_le_iff₀ ha).mpr (by linarith [show 6*√p ≤ a from le_max_left _ _])
  have h₂ : (3*√p)/a ≤ 3*√p*(L+1) := by
    rw [div_le_iff₀ ha,mul_assoc]
    exact le_mul_of_one_le_right (by positivity) (by
      rw [mul_comm]
      exact (div_le_iff₀ (by positivity : (0:ℝ) < L+1)).mp hv)
  have he : p*(3/a)^2 = ((3*√p)/a)*((3*√p)/a) := by
    rw [← sq,div_pow,div_pow,mul_pow,sq_sqrt hp]
    ring
  have hm : (⌊a*L⌋₊:ℝ) ≤ 6*√p*L := by
    unfold a
    rcases le_total (6*√p) (1/((L:ℝ)+1)) with h|h
    · rw [max_eq_right h,Nat.floor_eq_zero.mpr (by
        rw [div_mul_eq_mul_div,div_lt_one (by positivity)]
        linarith),Nat.cast_zero]
      positivity
    rw [max_eq_left h]
    exact Nat.floor_le (by positivity)
  refine ⟨a,ha,hu,?_,?_⟩
  · rw [he]
    nlinarith [show 0 ≤ 3*√p/a by positivity]
  rw [he]
  linarith [mul_le_mul h₁ h₂ (by positivity) (by norm_num),sqrt_nonneg p]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {S : Finset Point} {E : Point → Set Ω}

theorem tally_bound (hp : 0 ≤ p) (hE : ∀ y ∈ S, MeasurableSet (E y))
    (hj : ∀ T ⊆ S, μ.real (⋂ y ∈ T, E y) ≤ p^T.card) (z : Point) (L : ℕ) :
    ∫ ω, tally S z L E ω ∂μ ≤ 12*(L+1)*√p := by
  rw [integral_tally hE]
  rcases le_total (6*√p) 1 with hs|hs
  · obtain ⟨a,ha,hu,hq,hc⟩ := sparse_budget hp hs L
    exact (geometric_cut (a*L) (by positivity) hq _ (fun _ => measureReal_nonneg)
      (fun _ => measureReal_le_one) (fun i => selected_bound hp ha hu hj z L (i+1)) _).trans hc
  apply (Finset.sum_le_sum (fun _ _ => measureReal_le_one)).trans
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_one]
  nlinarith [mul_le_mul_of_nonneg_left hs (by positivity : (0:ℝ) ≤ L+1)]

end
end KPZ.Lattice
