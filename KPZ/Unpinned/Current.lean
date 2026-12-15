module

public import KPZ.Unpinned.Reverse
public import KPZ.ThreeJump.Formal

@[expose] public section

namespace KPZ.Unpinned

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift
noncomputable section

variable {σ : LineLaw} {ν : FieldLaw} {τ : Time}
  {w : Pair} {f g : Line} {F : Passage}

open ThreeJump Asymptotics

/- Both forward transitions in Lemma 35.1 act through the same field law ν,
by JointLimit.joint and JointLimit.reference.  The change of units
ℒ̂(s,x;t,y) = ℓ⁻² ℒ(s,ℓx;t,ℓy) with ℓ = (D/2)^(1/3) in §33 makes
the Brownian variance rate D/ℓ³ = 2.  Thus the two denominators D and
12D in that lemma are 2 and 24.  Reversing the transition changes
the sign of the mean current and the cubic exponent. -/

def reverseGain (τ : Time) (p q : ℝ) (w : Pair) :=
  reverse τ (addDrift (kink p q 0) w) 0 - w.1 0

theorem reverse_current (h : Normalized σ ν) (τ : Time) (p q : ℝ) :
    IdentDistrib (reverseGain τ p q) (fun w => -gain τ (kink (-p) (-q) 0) 0 w)
      (σ.prod ν : Measure Pair) (σ.prod ν) := by
  have ht : MeasurePreserving (reflect τ) (σ.prod ν : Measure Pair) (σ.prod ν) :=
    (MeasurePreserving.id _).prod (h.field.reversal.comp (h.field.translations 0 τ.val))
  have he : reverseGain τ p q =
      (fun w => -gain τ (kink (-p) (-q) 0) 0 w) ∘ Flat.sign ∘ reflect τ := by
    funext w
    have hk : -(w.1 + kink p q 0) = -w.1 + kink (-p) (-q) 0 := by
      ext x
      simp [kink]
      ring
    simp [reverseGain,reverse,Flat.back,Flat.sign,gain,reflect,addDrift,hk]
    ring
  rw [he]
  exact Flat.via ((Flat.sign_law h.brownian ν).comp ht) (measurable_gain _ _ _).neg

theorem reverse_jump {W A : ℝ≥0 → ℝ} (h : JointLimit ν W A) (hb : Brownian.Law σ 2)
    (τ : Time) (p q : ℝ) :
    (∫ w, exp ((p-q)/2 * reverseGain τ p q w) ∂(σ.prod ν : Measure Pair)) =
      exp (-(τ.val / 24 * (p^3-q^3))) := by
  have he := ((reverse_current (limit_assumptions h hb).1 τ p q).comp
    (show Measurable (fun x : ℝ => exp ((p-q)/2*x)) by fun_prop)).integral_eq
  refine he.trans ?_
  rw [show -(τ.val / 24 * (p^3-q^3)) = τ.val / 24 * ((-p)^3-(-q)^3) by ring,
    ← lemma_35_1 h hb]
  apply integral_congr_ae
  filter_upwards with w
  simp only [Function.comp_apply]
  congr 1
  ring

def reverseExpansion (σ : LineLaw) (ν : FieldLaw) (τ : Time) (p q : ℝ) (n : ℕ) :=
  ∑ k ∈ Finset.range n, (((p-q)/2)^k / k.factorial) *
    ∫ w, (reverseGain τ p q w)^k ∂(σ.prod ν : Measure Pair)

theorem reverse_expansion (h : Normalized σ ν) (τ : Time) (p q : ℝ) (n : ℕ) :
    reverseExpansion σ ν τ p q n = expansion σ ν τ (-p) (-q) n := by
  apply Finset.sum_congr rfl
  intro k _
  have he := ((reverse_current h τ p q).comp
    (show Measurable (fun x : ℝ => x^k) by fun_prop)).integral_eq
  have hh : (∫ w, (reverseGain τ p q w)^k ∂(σ.prod ν : Measure Pair)) =
      ∫ w, (-gain τ (kink (-p) (-q) 0) 0 w)^k ∂(σ.prod ν : Measure Pair) := he
  unfold expectation
  rw [hh,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with w
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← mul_pow,← mul_pow]
  congr 2
  ring

theorem formal_reverse {W A : ℝ≥0 → ℝ} (h : JointLimit ν W A) (hb : Brownian.Law σ 2)
    (τ : Time) (n : ℕ) :
    (fun v : ℝ × ℝ => reverseExpansion σ ν τ v.1 v.2 (n+1) -
      series (n/3+1) (-(τ.val/24 * (v.1^3-v.2^3)))) =o[𝓝 0] fun v => ‖v‖^n := by
  have ht : Tendsto (fun v : ℝ × ℝ => -v) (𝓝 0) (𝓝 0) := by simpa using
    (continuous_neg.tendsto (0 : ℝ × ℝ))
  apply ((formal_35_1 h hb τ n).comp_tendsto ht).congr
  · intro v
    simp only [Function.comp_apply,Prod.fst_neg,Prod.snd_neg,
      reverse_expansion (limit_assumptions h hb).1]
    congr 2
    ring
  intro v
  simp

end
end KPZ.Unpinned
