module

public import KPZ.RealMotion.Fixed
public import KPZ.Comparison.Motion.Scales

@[expose] public section

namespace KPZ.SharpMean

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Intervals Calibration Fields Comparison.Endpoint Comparison.Shape Comparison.Motion

variable {a b c d e u v r z ξ ξ' q p ε η δ A K M D H C R : ℝ} {t h n : ℝ≥0}
  {x y i j k o : ℤ} {ω : Slice} {ρ : Timeline} {S : Set ℝ}

/-- Shape cost measured in units of β(t), with the central unit included. -/
def size (t : ℝ≥0) (x : ℤ) := 1+shapeCost t 0 x / beta t

def error (t : ℝ≥0) (x : ℤ) (ξ : ℝ) := beta t * size t x ^ ξ

theorem size_mul (t : ℝ≥0) (x : ℤ) :
    size t x * beta t = beta t + shapeCost t 0 x := by
  rw [size,add_mul,one_mul,div_mul_cancel₀ _ (beta_pos t).ne']

theorem size_one (h : 0 ≤ shapeCost t 0 x) : 1 ≤ size t x :=
  le_add_of_nonneg_right (div_nonneg h (beta_pos _).le)

theorem size_le (ht : 1 ≤ t) (hx : |(x:ℝ)| ≤ t) :
    size t x ≤ (1+speed)*t := by
  have ht' := NNReal.coe_pos.mpr (zero_lt_one.trans_le ht)
  have he : |((x:ℝ)-↑(0:ℤ))/t| ≤ 1 := by
    simpa [abs_div,abs_of_pos ht',div_le_iff₀ ht'] using hx
  have hs := shapeCost_nonneg he
  have hu := mul_le_mul_of_nonneg_left (loss_upper he) ht'.le
  change shapeCost t 0 x ≤ _ at hu
  unfold size
  linarith only [hu,div_le_self hs (beta_one_le t),show (1:ℝ) ≤ t from ht]

theorem shape_abs (t : ℝ≥0) (x : ℤ) : shapeCost t 0 |x| = shapeCost t 0 x := by
  simp only [shapeCost,Int.cast_zero,sub_zero,Int.cast_abs]
  rw [show |(x:ℝ)|/t = |(x:ℝ)/t| by rw [abs_div,abs_of_nonneg t.coe_nonneg],loss_abs]

theorem shape_scaled (t : ℝ≥0) (x : ℤ) (j : ℕ) :
    shapeCost ((2:ℝ≥0)^j*t) 0 ((2:ℤ)^j*x) = (2:ℝ)^j*shapeCost t 0 x := by
  simp only [shapeCost,Int.cast_zero,sub_zero,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,
    NNReal.coe_mul,NNReal.coe_pow,NNReal.coe_ofNat]
  rw [mul_div_mul_left _ _ (by positivity),mul_assoc]

theorem shape_twice (t : ℝ≥0) (x : ℤ) :
    shapeCost (t+t) 0 (2*x) = 2*shapeCost t 0 x := by
  simpa [two_mul] using shape_scaled t x 1

theorem doubled (x : ℤ) : |((2*x:ℤ):ℝ)| = 2*|(x:ℝ)| := by
  rw [Int.cast_mul,Int.cast_ofNat,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]

theorem later {P : ℝ≥0 → Prop} (h : ∀ᶠ t in atTop, P t) :
    ∀ᶠ t : ℝ≥0 in atTop, P (t+t) := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  exact (eventually_ge_atTop T).mono fun _ ht => hT _ (ht.trans (le_add_of_nonneg_right zero_le))

end
end KPZ.SharpMean
