module

public import KPZ.CurrentDerivatives.Centered

@[expose] public section

namespace KPZ.CurrentDerivatives

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal ContDiff
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift ThreeJump Set
noncomputable section

variable {σ : LineLaw} {ν : FieldLaw} {τ : Time}
  {w : Pair} {f g : Line} {F : Passage}
  {a b c d p q r s t u R L C D M K : ℝ} {i j k m n : ℕ} {x y v z : Slopes}

open Response (NormBound)

def mean (σ : LineLaw) (ν : FieldLaw) (φ : Slopes → Pair → ℝ) (x : Slopes) :=
  ∫ w, φ x w ∂(σ.prod ν : Measure Pair)

structure Local (L : ℝ) (φ : Slopes → Pair → ℝ) : Prop where
  measurable : ∀ x, Measurable (φ x)
  shift : ∀ x y w, φ (x+y) w =
    φ x (addDrift (Jump.slope (-L) 0 L y.1 y.2) w)

variable {φ ψ : Slopes → Pair → ℝ}

theorem Local.sub (h : Local L φ) (h' : Local L ψ) : Local L (φ-ψ) :=
  ⟨fun x => (h.measurable x).sub (h'.measurable x),fun x y w => by
    simp only [Pi.sub_apply,h.shift,h'.shift]⟩

theorem Local.change (h : Local L φ) (hb : Brownian.Law σ 2) (ν : FieldLaw)
    (hL : 0 < L) (x : Slopes) :
    (fun y => mean σ ν φ (x+y)) = fun y => centered σ ν L (φ x) (√L • y) := by
  funext y
  have ht := (Jump.shift hb (neg_neg_of_pos hL) hL y.1 y.2).2 ν (h.measurable x)
  rw [mean,show φ (x+y) = _ from funext (h.shift x y),ht,centered,Laplace.transform,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with w
  have hs := energy_scaled hL w.1 (√L • y)
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    mul_div_cancel_left₀ _ (sqrt_pos.mpr hL).ne'] at hs
  rw [hs,gaussian,smul_eq_mul,← mul_assoc,← exp_add,sub_eq_neg_add,functional]

theorem Local.smooth (h : Local L φ) (hb : Brownian.Law σ 2) (hL : 0 < L)
    (hg : NormBound (σ.prod ν : Measure Pair) (φ 0) 2 C) :
    ContDiff ℝ ∞ (mean σ ν φ) := by
  have he := h.change hb ν hL 0
  simp only [zero_add] at he
  change mean σ ν φ = _ at he
  rw [he]
  exact (smooth_centered hb hL hg).comp (contDiff_id.const_smul _)

theorem Local.bound (h : Local L φ) (hb : Brownian.Law σ 2) (hL : 0 < L)
    (hg : NormBound (σ.prod ν : Measure Pair) (φ x) 2 C) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (mean σ ν φ) x‖ ≤ (√L)^n * (constant n * C) := by
  have he := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := mean σ ν φ) n x 0
  rw [h.change hb ν hL,add_zero,iteratedFDeriv_comp_const_smul _
    ((smooth_centered hb hL hg).of_le (by simp))] at he
  simp only [smul_zero] at he
  rw [← he,norm_smul,Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (centered_bound hb hL hg n) (by positivity)

end
end KPZ.CurrentDerivatives
