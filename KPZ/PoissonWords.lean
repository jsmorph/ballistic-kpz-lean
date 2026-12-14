module

public import KPZ.Thinning
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

namespace KPZ

open MeasureTheory Real
open scoped NNReal ENNReal
noncomputable section

scoped instance : MeasurableSpace History := ⊤
scoped instance : DiscreteMeasurableSpace History := ⟨fun _ => trivial⟩

def weight (N : ℕ) (t : ℝ≥0) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (exp (-(N : ℝ) * t) * (t : ℝ) ^ n / n.factorial)

theorem weight_moment (N : ℕ) (t : ℝ≥0) {v : ℝ} (hv : 0 ≤ v) :
    ∑' n, weight N t n * ENNReal.ofReal (v^n) =
      ENNReal.ofReal (exp ((v-N)*t)) := by
  have hs := (NormedSpace.expSeries_div_hasSum_exp (v * (t : ℝ))).mul_left
    (exp (-(N : ℝ) * t))
  rw [← exp_eq_exp_ℝ, ← exp_add, show -(N:ℝ) * t + v * t = (v-N)*t by ring] at hs
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs.summable]
  refine tsum_congr fun n => ?_
  rw [weight, ← ENNReal.ofReal_mul (by positivity), mul_pow]
  congr 1
  ring

theorem weight_mass (N : ℕ) (t : ℝ≥0) :
    ∑' n, weight N t n * (N : ℝ≥0∞)^n = 1 := by
  simpa [ENNReal.ofReal_pow (Nat.cast_nonneg N : 0 ≤ (N : ℝ))] using
    weight_moment N t (Nat.cast_nonneg N)

def historyLaw (B : Box) (t : ℝ≥0) : Measure History :=
  Measure.sum fun n => weight B.card t n • ∑ r ∈ words B n, Measure.dirac r

theorem history_integral (B : Box) (t : ℝ≥0) (f : History → ℝ≥0∞) :
    ∫⁻ r, f r ∂historyLaw B t =
      ∑' n, weight B.card t n * ∑ r ∈ words B n, f r := by
  rw [historyLaw,lintegral_sum_measure]
  simp only [lintegral_smul_measure,lintegral_finsetSum_measure,lintegral_dirac,smul_eq_mul]

instance (B : Box) (t : ℝ≥0) : IsProbabilityMeasure (historyLaw B t) := by
  constructor
  simpa [weight_mass] using history_integral B t (fun _ => 1)

theorem reverse_historyLaw (B : Box) (t : ℝ≥0) :
    (historyLaw B t).map List.reverse = historyLaw B t := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf .of_discrete,history_integral,history_integral]
  simp_rw [words_sum_reverse]

theorem double_sum (f : ℕ → ℕ → ℝ≥0∞) :
    ∑' i, ∑' j, f i j = ∑' n, ∑ k ∈ Finset.range (n+1), f k (n-k) := by
  rw [← tsum_prod, ← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq
    (fun p : ℕ × ℕ => f p.1 p.2), tsum_sigma']
  refine tsum_congr fun n => ?_
  rw [tsum_fintype, ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ f]
  conv_rhs => rw [← Finset.sum_finset_coe]
  rfl

theorem weight_split (a b : ℕ) (t : ℝ≥0) {n k : ℕ} (hk : k ≤ n) :
    weight (b+a) t n * n.choose k = weight a t k * weight b t (n-k) := by
  unfold weight
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Nat.cast_add, Nat.cast_choose ℝ hk,
    show -((b : ℝ) + a)*t = -(a : ℝ)*t + -(b : ℝ)*t by ring,
    exp_add, show (t : ℝ) ^ n = (t : ℝ)^k * (t : ℝ)^(n-k) by rw [← pow_add,Nat.add_sub_of_le hk]]
  field_simp

theorem restrict_historyLaw {A B : Box} (h : A ⊆ B) (t : ℝ≥0) :
    (historyLaw B t).map (restrict A) = historyLaw A t := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf .of_discrete, history_integral, history_integral]
  let d := (B \ A).card
  have e : d + A.card = B.card := Finset.card_sdiff_add_card_eq_card h
  have he := weight_mass d t
  conv_rhs => rw [← mul_one (∑' n, _), ← he, ← ENNReal.tsum_mul_right]
  simp_rw [← ENNReal.tsum_mul_left (f := fun n => weight d t n * (d : ℝ≥0∞)^n)]
  rw [double_sum]
  refine tsum_congr fun n => ?_
  rw [words_sum_restrict h, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hsplit := weight_split A.card d t (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
  rw [e] at hsplit
  rw [nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  simp only [d] at *
  rw [← mul_assoc, mul_comm (_ ^ _), ← mul_assoc, hsplit]
  ac_rfl

end
end KPZ
