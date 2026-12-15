module

public import KPZ.CurrentDerivatives.Window

@[expose] public section

namespace KPZ.CurrentDerivatives

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal ContDiff
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift ThreeJump Set
noncomputable section

variable {σ : LineLaw} {ν : FieldLaw} {τ : Time}
  {w : Pair} {f g : Line} {F : Passage}
  {a b c d p q r s t u R L C D M K : ℝ} {i j k m n : ℕ} {x y v z : Slopes}

open Comparison.Endpoint
open Response (NormBound)
variable {A T : ℝ≥0}

structure Bounds (σ : LineLaw) (ν : FieldLaw) (m : ℕ) (A T : ℝ≥0) where
  normalized : Normalized σ ν
  C : ℝ
  p : ℝ
  K : ℝ
  large : 1 ≤ C
  power : 1 ≤ p
  pos : 0 < K
  event : ∀ {τ : Time}, τ.val ≤ T → ∀ {x : Slopes}, ‖x‖ ≤ A → ∀ {u : ℝ}, 1 ≤ u →
    Except (σ.prod ν : Measure Pair) (C*exp (-u)) fun w =>
      Bound canonicalHeight canonicalWidth C p τ u (addDrift (input x) w) 0
  full : ∀ {τ : Time}, τ.val ≤ T → ∀ {x : Slopes}, ‖x‖ ≤ A →
    NormBound (σ.prod ν : Measure Pair) (value τ m x) 4 (K * canonicalHeight τ ^ m)
  finite : ∀ {τ : Time}, τ.val ≤ T → ∀ {x : Slopes}, ‖x‖ ≤ A → ∀ {R : ℝ}, 0 ≤ R →
    NormBound (σ.prod ν : Measure Pair) (window τ m R x) 4 (K * canonicalHeight τ ^ m)

theorem bounds (h : Normalized σ ν) (m : ℕ) (A T : ℝ≥0) :
    Nonempty (Bounds σ ν m A T) := by
  obtain ⟨C,p,hC,hp,hb⟩ := h.bounds (A+A) T
  have hc := zero_lt_one.trans_le hC
  have he {τ : Time} (ht : τ.val ≤ T) {x : Slopes} (hx : ‖x‖ ≤ A) {u : ℝ} (hu : 1 ≤ u) :
      Except (σ.prod ν : Measure Pair) (C*exp (-u)) fun w =>
        Bound canonicalHeight canonicalWidth C p τ u (addDrift (input x) w) 0 := by
    apply (hb τ ht 0 u hu).imp
    intro w hw
    exact hw _ (kink_lip (L := A) (p := x.1) (q := x.2)
      ((norm_fst_le x).trans hx) ((norm_snd_le x).trans hx) 0)
      0 (by simpa using (canonicalWidth_pos τ).le)
  obtain ⟨K,hK,hk⟩ := Fields.norms_of_exponential (μ := (σ.prod ν : Measure Pair))
    (p := 4) (by norm_num) (by norm_num) (show 0 < max C (C^m) by positivity) (p*m)
  have hn {τ : Time} (ht : τ.val ≤ T) {x : Slopes} (hx : ‖x‖ ≤ A)
      {φ : Pair → ℝ} (hm : Measurable φ) (hl : ∀ w u, 1 ≤ u →
        Bound canonicalHeight canonicalWidth C p τ u (addDrift (input x) w) 0 →
          |φ w| ≤ (C*u^p*canonicalHeight τ)^m) :
      NormBound (σ.prod ν : Measure Pair) φ 4 (K * canonicalHeight τ ^ m) := by
    apply hk (pow_pos (canonicalHeight_pos τ) m) hm
    intro u hu
    have hd := zero_lt_one.trans_le hu
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)
    apply le_trans _ (he ht hx hu)
    apply measureReal_mono _ (measure_ne_top _ _)
    intro w hw hw'
    apply (show max C (C^m) * canonicalHeight τ ^ m * u^(p*(m:ℝ)) < |φ w| from hw).not_ge
    apply (hl w u hu hw').trans
    rw [mul_pow,mul_pow,Real.rpow_mul_natCast hd.le,mul_right_comm (C^m)]
    have h₀ := canonicalHeight_pos τ
    gcongr
    exact le_max_right _ _
  refine ⟨⟨h,C,p,K,hC,hp,hK,he,fun {τ} ht {x} hx =>
    hn ht hx (measurable_value _ _ _) ?_,fun {τ} ht {x} hx {R} hr =>
    hn ht hx (continuous_window _ _ _ _).measurable ?_⟩⟩
  · intro w u hu hw
    rw [value,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hw.change m
  intro w u hu hw
  rw [window,abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hw.restrict (S := Icc (-R) R) ⟨neg_nonpos.mpr hr,hr⟩) m

end
end KPZ.CurrentDerivatives
