module

public import KPZ.CurrentDerivatives.Uniform

@[expose] public section

namespace KPZ.CurrentDerivatives

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ContDiff
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift ThreeJump Set
noncomputable section

variable {σ : LineLaw} {ν : FieldLaw} {τ : Time}
  {w : Pair} {f g : Line} {F : Passage}
  {a c d p q r s t u R L C D M K : ℝ} {i j k m n : ℕ} {x y v z : Slopes}

/-- The two arguments of the current moment are the drifts to the left and
right of the origin.  The cutoff argument of g is the physical radius. -/
structure Estimates (m : ℕ) (f : Time → Slopes → ℝ) (g : Time → ℝ → Slopes → ℝ) : Prop where
  smooth : ∀ τ, ContDiff ℝ ∞ (f τ)
  finite : ∀ τ R, 0 ≤ R → ContDiff ℝ ∞ (g τ R)
  bound : ∀ (k : ℕ) (A T : ℝ≥0), ∃ H d : ℝ, 0 < H ∧ 0 < d ∧
    ∀ (τ : Time), τ.val ≤ T → ∀ x : Slopes, ‖x‖ ≤ A →
      ‖iteratedFDeriv ℝ k (f τ) x‖ ≤ H * scale τ m k ∧
      ∀ R : ℝ, 0 ≤ R →
        ‖iteratedFDeriv ℝ k (f τ) x - iteratedFDeriv ℝ k (g τ (R*canonicalWidth τ)) x‖ ≤
          H * scale τ m k * exp (-d*R^d)

theorem forward (h : Normalized σ ν) (m : ℕ) :
    Estimates m (fun τ => fullMean σ ν τ m) (fun τ R => finiteMean σ ν τ m R) := by
  refine ⟨fun _ => smooth h _ _,?_,?_⟩
  · intro τ R hr
    obtain ⟨b⟩ := bounds h m 0 ⟨τ.val,τ.property.le⟩
    exact b.smooth_window (τ := τ) le_rfl hr
  intro k A T
  obtain ⟨b⟩ := bounds h m (A+1) T
  obtain ⟨H,d,hH,hd,hb⟩ := b.derivative_estimate k
  refine ⟨H,d,hH,hd,fun τ ht x hx => hb ht (x := x) ?_⟩
  exact hx.trans_lt (by simp)

def parity (m : ℕ) : ℝ →ₗᵢ[ℝ] ℝ where
  toLinearMap := ((-1:ℝ)^m) • LinearMap.id
  norm_map' := fun x => by
    simp [Real.norm_eq_abs]

def conjugate (m : ℕ) (f : Slopes → ℝ) (x : Slopes) := parity m (f (-x))

private theorem smooth_conjugate {f : Slopes → ℝ} (m : ℕ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (conjugate m f) :=
  (parity m).toContinuousLinearMap.contDiff.comp (hf.comp contDiff_id.neg)

private theorem norm_conjugate {f : Slopes → ℝ} (m k : ℕ)
    (hf : ContDiff ℝ ∞ f) (x : Slopes) :
    ‖iteratedFDeriv ℝ k (conjugate m f) x‖ = ‖iteratedFDeriv ℝ k f (-x)‖ := by
  have hg : ContDiff ℝ ∞ (fun z => f ((-1:ℝ) • z)) := hf.comp (contDiff_id.const_smul _)
  have he : conjugate m f = (parity m) ∘ (fun z => f ((-1:ℝ) • z)) := by
    ext z
    simp [conjugate]
  rw [he,(parity m).norm_iteratedFDeriv_comp_left hg.contDiffAt (by simp),
    iteratedFDeriv_comp_const_smul _ (hf.of_le (by simp))]
  simp [norm_smul]

theorem Estimates.reflected {f : Time → Slopes → ℝ} {g : Time → ℝ → Slopes → ℝ}
    (h : Estimates m f g) :
    Estimates m (fun τ => conjugate m (f τ)) (fun τ R => conjugate m (g τ R)) := by
  refine ⟨fun τ => smooth_conjugate m (h.smooth τ),fun τ R hr =>
    smooth_conjugate m (h.finite τ R hr),?_⟩
  intro k A T
  obtain ⟨H,d,hH,hd,hb⟩ := h.bound k A T
  refine ⟨H,d,hH,hd,fun τ ht x hx => ?_⟩
  have hh := hb τ ht (-x) (by simpa)
  rw [norm_conjugate _ _ (h.smooth τ)]
  refine ⟨hh.1,fun R hr => ?_⟩
  have hR := mul_nonneg hr (canonicalWidth_pos τ).le
  have hf := h.smooth τ
  have hg := h.finite τ _ hR
  have he : conjugate m (f τ) - conjugate m (g τ (R*canonicalWidth τ)) =
      conjugate m (f τ - g τ (R*canonicalWidth τ)) := by
    ext z
    simp [conjugate]
  rw [← iteratedFDeriv_sub_apply ((smooth_conjugate m hf).of_le (by simp)).contDiffAt
    ((smooth_conjugate m hg).of_le (by simp)).contDiffAt,he,
    norm_conjugate (f := f τ - g τ (R*canonicalWidth τ)) _ _ (hf.sub hg),
    iteratedFDeriv_sub_apply (hf.of_le (by simp)).contDiffAt (hg.of_le (by simp)).contDiffAt]
  exact hh.2 R hr

end
end KPZ.CurrentDerivatives
