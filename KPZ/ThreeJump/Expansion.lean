module

public import KPZ.ThreeJump.Taylor

@[expose] public section

namespace KPZ.ThreeJump

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Jump
noncomputable section

variable {σ : LineLaw} {ν : FieldLaw} {τ : Time}
  {a b c p q r s x y z u R A B C K : ℝ} {w : Pair}

def expansion (σ : LineLaw) (ν : FieldLaw) (τ : Time) (p q : ℝ) (n : ℕ) :=
  ∑ k ∈ Finset.range n, (((p-q)/2)^k / k.factorial) * expectation σ ν τ p q (· ^ k)

theorem expectation_series (h : Normalized σ ν) (τ : Time) (p q : ℝ) (n : ℕ) :
    Integrable (fun w => series n ((p-q)/2 * gain τ (kink p q 0) 0 w))
      (σ.prod ν : Measure Pair) ∧
    expectation σ ν τ p q (fun x => series n ((p-q)/2 * x)) = expansion σ ν τ p q n := by
  have hi (k : ℕ) (_ : k ∈ Finset.range n) :=
    (power_integrable h τ p q k).const_mul (((p-q)/2)^k / k.factorial)
  simp only [expectation,series,expansion,mul_pow,mul_div_right_comm]
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi]
  simp only [integral_const_mul]

theorem expansion_bound (h : Normalized σ ν) (hs : Spatial.OutputBound σ ν)
    (ha : Flat.Adjoint σ ν) (τ : Time) (p q : ℝ) (n : ℕ) :
    |moment σ ν τ p q - expansion σ ν τ p q n| ≤ |(p-q)/2|^n *
      (expectation σ ν τ p q (fun x => |x|^n) +
        moment σ ν τ p q * expectation σ ν τ (-p) (-q) (fun x => |x|^n)) := by
  have hi (a b : ℝ) :
      Integrable (fun w => |gain τ (kink a b 0) 0 w|^n) (σ.prod ν : Measure Pair) := by
    simpa only [abs_pow] using (power_integrable h τ a b n).abs
  obtain ⟨hw,he⟩ := weighted h hs ha τ p q (g := fun x => |x|^n) (by fun_prop)
    (fun _ => by positivity) (hi (-p) (-q))
  obtain ⟨ht,hf⟩ := expectation_series h τ p q n
  have hm := moment_integrable h hs ha τ p q
  rw [← hf,← he]
  unfold moment expectation
  rw [← integral_sub hm ht,← integral_add (hi p q) hw,← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono (hm.sub ht).abs
    (((hi p q).add hw).const_mul _) (fun w => ?_))
  apply (remainder_le n _).trans
  simp only [abs_mul,mul_pow]
  exact le_of_eq (by ring)

private theorem moment_bound (h : Normalized σ ν) (hs : Spatial.OutputBound σ ν)
    (ha : Flat.Adjoint σ ν) {L T : ℝ≥0} (ht : τ.val ≤ T) (hp : |p| ≤ L) (hq : |q| ≤ L) :
    moment σ ν τ p q ≤ exp ((T:ℝ)/24 * ((L:ℝ)^3 + (L:ℝ)^3)) := by
  rw [show moment σ ν τ p q = _ from jump h hs ha τ p q,exp_le_exp]
  apply (le_abs_self _).trans
  rw [abs_mul,abs_of_pos (div_pos τ.property (by norm_num))]
  have h₁ := τ.property
  refine mul_le_mul (by gcongr) ((abs_sub _ _).trans ?_) (abs_nonneg _) (by positivity)
  rw [abs_pow,abs_pow]
  gcongr

theorem uniform_expansion (h : Normalized σ ν) (hs : Spatial.OutputBound σ ν)
    (ha : Flat.Adjoint σ ν) (n : ℕ) (L T : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : Time, τ.val ≤ T → ∀ p q : ℝ, |p| ≤ L → |q| ≤ L →
      |exp (τ.val / 24 * (p^3-q^3)) - expansion σ ν τ p q n| ≤
        C * (|(p-q)/2| * canonicalHeight τ)^n := by
  obtain ⟨C,hC,hb⟩ := power_bounds h n L T
  let K := exp ((T:ℝ)/24 * ((L:ℝ)^3 + (L:ℝ)^3))
  have hK : 0 < K := exp_pos _
  refine ⟨(1+K)*C^n,by positivity,fun τ ht p q hp hq => ?_⟩
  have hm : moment σ ν τ p q ≤ K := moment_bound h hs ha ht hp hq
  have h₁ := (hb τ ht p q hp hq).2
  have h₂ := (hb τ ht (-p) (-q) (by simpa) (by simpa)).2
  have h₃ := mul_le_mul_of_nonneg_left h₂ (moment_pos h hs ha τ p q).le
  have h₄ := canonicalHeight_pos τ
  rw [← jump h hs ha]
  refine (expansion_bound h hs ha τ p q n).trans ?_
  apply (mul_le_mul_of_nonneg_left (add_le_add h₁
    (h₃.trans (mul_le_mul_of_nonneg_right hm (by positivity)))) (by positivity)).trans
  rw [mul_pow,mul_pow]
  exact le_of_eq (by ring)

end
end KPZ.ThreeJump
