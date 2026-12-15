module

public import KPZ.SlabGraph.Changes
public import KPZ.Response.TailMoments

@[expose] public section

namespace KPZ.SlabGraph

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
open Calibration Fields BoxBounds Comparison.Endpoint
noncomputable section

variable {n s : ℕ} {a b A u v C D K q δ ε : ℝ} {x y : ℤ}

open Response
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {f : Ω → ℝ} {p : ℝ≥0∞} {m : ℕ}

private theorem tail_power (hp : 1 ≤ a)
    (hm : (m:ℝ) ≤ q*a+1) (hu : 1 ≤ u) :
    exp (-((q+3)*a*u)) ≤ 1/u^(m+2) := by
  have hu' := zero_lt_one.trans_le hu
  rw [exp_neg,one_div]
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  rw [← rpow_natCast,rpow_def_of_pos hu']
  apply exp_monotone
  have h : ((m+2:ℕ):ℝ) ≤ (q+3)*a := by push_cast; nlinarith
  rw [mul_comm _ u]
  exact mul_le_mul (log_le_self hu'.le) h (by positivity) hu'.le

private theorem root_factor (hp : 1 ≤ a) (hm : (m:ℝ) ≤ q*a+1)
    (hC : 0 < C) :
    (1+2^m*C*shellSum)^a⁻¹ ≤ 2^(q+1)*(1+C*shellSum) := by
  have hs := shellSum_pos
  have hp' := zero_lt_one.trans_le hp
  apply le_trans (b := ((2^(q+1)*(1+C*shellSum))^a)^a⁻¹) _
    (rpow_rpow_inv (by positivity) hp'.ne').le
  apply rpow_le_rpow (by positivity) _ (by positivity)
  rw [mul_rpow (by positivity) (by positivity),← rpow_mul (by norm_num)]
  have h₁ : (2:ℝ)^m ≤ 2^((q+1)*a) := by
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h₂ : 1+C*shellSum ≤ (1+C*shellSum)^a :=
    self_le_rpow_of_one_le (le_add_of_nonneg_right (by positivity)) hp
  apply le_trans _ (mul_le_mul h₁ h₂ (by positivity) (by positivity))
  linarith only [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := m)]

def momentFactor (q C : ℝ) := (2^(q+1)*(1+C*shellSum))*(q+3)^q

theorem momentFactor_pos (hq : 1 ≤ q) (hC : 0 < C) : 0 < momentFactor q C := by
  have hs := shellSum_pos
  unfold momentFactor
  positivity

theorem norm_tail (hC : 0 < C) (hq : 1 ≤ q) (ha : 0 < a) (hf : Measurable f)
    (h : ∀ u : ℝ, 1 ≤ u → μ.real {ω | a*u^q < |f ω|} ≤ C*exp (-u))
    (hp : 1 ≤ p) (hp' : p ≠ ∞) :
    NormBound μ f p (momentFactor q C*a*p.toReal^q) := by
  have hp₁ : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp' hp
  have hp₀ := zero_lt_one.trans_le hp₁
  let m := ⌈q*p.toReal⌉₊
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hm' : (m:ℝ) ≤ q*p.toReal+1 := (Nat.ceil_lt_add_one (by positivity)).le
  let D := a * ((q+3)*p.toReal)^q
  have hD : 0 < D := by unfold D; positivity
  apply NormBound.mono (norm_of_tail hp hp' hm (Nat.le_ceil (q*p.toReal)) hD hC hf ?_)
  · apply (mul_le_mul_of_nonneg_right (root_factor hp₁ hm' hC) hD.le).trans_eq
    unfold momentFactor D
    rw [mul_rpow (by positivity) hp₀.le]
    ring
  intro u hu
  have ht := h ((q+3)*p.toReal*u)
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) hp₁) hu)
  rw [mul_rpow (by positivity) (by positivity),← mul_assoc a,mul_comm _ (u^q)] at ht
  apply ht.trans
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (tail_power hp₁ hm' hu) hC.le

theorem center {b : ℝ} (h : NormBound μ (fun ω => f ω - b) p a)
    (hp : 1 ≤ p) (hp' : p ≠ ∞) :
    NormBound μ (fun ω => f ω - ∫ v, f v ∂μ) p (2*a) := by
  let g := fun ω => f ω - b
  have hg : NormBound μ (fun _ => ∫ ω, g ω ∂μ) p a :=
    ⟨memLp_const _,by
      rw [lpNorm_const' (zero_lt_one.trans_le hp).ne' hp',probReal_univ,one_rpow,mul_one,
        Real.norm_eq_abs]
      exact h.mean hp⟩
  rw [two_mul]
  apply (h.sub hg hp).congr
  have hi : Integrable f μ := by
    convert (h.finite.integrable hp).add (integrable_const b) using 1
    ext
    simp
  filter_upwards with ω
  simp [g,integral_sub hi (integrable_const b)]

end

end KPZ.SlabGraph
