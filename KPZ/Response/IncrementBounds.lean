module

public import KPZ.Response.WalkCosts

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open scoped ENNReal

def increment (s t : ℤ) := walk t - walk s

@[fun_prop] theorem measurable_increment (s t : ℤ) : Measurable (increment s t) :=
  (measurable_walk _).sub (measurable_walk _)

theorem increment_eq (s t : ℤ) : increment s t = walk (t-s) ∘ translate s := by
  funext x
  simp [increment,walk_translate]

variable {P : Measure Heights} {C A : ℝ} {s t : ℤ} {ℓ : ℕ}

theorem Diffusive.increment_moments (h : Diffusive P)
    (ht : ∀ i, MeasurePreserving (translate i) P P)
    {m : ℕ} (hm : 0 < m) :
    ∃ K : ℝ, 0 < K ∧ ∀ (s t : ℤ) (ℓ : ℕ), (t-s).natAbs ≤ ℓ →
      NormBound P (increment s t) m (K * √(ℓ:ℝ)) := by
  obtain ⟨K,hK,h'⟩ := h m hm
  refine ⟨K,hK,?_⟩
  intro s t ℓ hst
  rw [increment_eq]
  apply ((h' _).comp (ht s)).mono
  gcongr

structure WalkBounds (P : Measure Heights) (C : ℝ) : Prop where
  centered : ∀ i, (∫ x, walk i x ∂P) = 0
  fourth : ∀ (s t : ℤ) (ℓ : ℕ), (t-s).natAbs ≤ ℓ →
    NormBound P (increment s t) 4 (C * √(ℓ:ℝ))

theorem Diffusive.bounds (h : Diffusive P) (ht : ∀ i, MeasurePreserving (translate i) P P)
    (hc : ∀ i, (∫ x, walk i x ∂P) = 0) : ∃ C : ℝ, 0 < C ∧ WalkBounds P C := by
  obtain ⟨C,hC,h₄⟩ := h.increment_moments ht (by decide : 0 < 4)
  exact ⟨C,hC,hc,by simpa using h₄⟩

theorem WalkBounds.mono (h : WalkBounds P C) (hA : C ≤ A) : WalkBounds P A :=
  ⟨h.centered,fun s t ℓ hst => (h.fourth s t ℓ hst).mono
    (mul_le_mul_of_nonneg_right hA (sqrt_nonneg _))⟩

variable [IsProbabilityMeasure P]

theorem WalkBounds.second (h : WalkBounds P C) (i : ℤ) : MemLp (walk i) 2 P := by
  have hi := ((h.fourth 0 i i.natAbs (by simp)).down (by norm_num : (2 : ℝ≥0∞) ≤ 4)).finite
  rwa [increment,show walk 0 = 0 from funext walk_zero,sub_zero] at hi

theorem WalkBounds.integrable (h : WalkBounds P C) (i : ℤ) : Integrable (walk i) P :=
  (h.second i).integrable (by norm_num)

theorem WalkBounds.increment (h : WalkBounds P C) (hl : (t-s).natAbs ≤ ℓ) :
    NormBound P (Response.increment s t) 2 (C*√(ℓ:ℝ)) :=
  (h.fourth s t ℓ hl).down (by norm_num)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ}

theorem NormBound.const (μ : Measure Ω) [IsProbabilityMeasure μ] (hA : 0 ≤ A) :
    NormBound μ (fun _ => A) 2 A := by
  refine ⟨memLp_const _,?_⟩
  rw [lpNorm_const (by norm_num) (NeZero.ne _),Real.norm_of_nonneg hA,probReal_univ,
    Real.one_rpow,mul_one]

theorem NormBound.bounded (hf : Measurable X) (hA : 0 ≤ A) (hh : ∀ x, |X x| ≤ A) :
    NormBound μ X 2 A :=
  (NormBound.const μ hA).mono_ae hf.aestronglyMeasurable
    (ae_of_all _ fun x => (hh x).trans (le_abs_self _))

theorem NormBound.cube (h : NormBound μ X 4 A) :
    NormBound μ (fun x => |X x|^3) 1 (A^3) := by
  have h' := h.down (by norm_num : (2 : ℝ≥0∞) ≤ 4)
  have h₁ := (h'.abs.mul h.abs.sq : NormBound μ _ 1 _)
  rw [← pow_succ',← pow_succ'] at h₁
  exact h₁

theorem NormBound.square_error (h : NormBound μ X 4 (C*√(ℓ:ℝ))) {V : ℝ≥0} :
    NormBound μ (fun x => (X x)^2 - (V:ℝ)*ℓ) 2 ((C^2+V)*ℓ) := by
  have hs := h.sq.sub (NormBound.const μ (by positivity : 0 ≤ (V:ℝ)*ℓ)) (by norm_num)
  rw [mul_pow,sq_sqrt (by positivity),← add_mul] at hs
  exact hs

end Response

end
end KPZ
