module

public import KPZ.Trace.Rates

@[expose] public section

namespace KPZ.Trace

open MeasureTheory Real Set Penalty KPZ.Lattice Filter Topology
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : Point → Ω → ℝ} {A r R : ℕ} {H δ M : ℝ}

open Savings
open scoped NNReal

variable {B C F U W G d η τ : ℝ} {D K N b k : ℕ} {a : ℝ≥0}

structure Regular (μ : Measure Ω) (Z : Point → Ω → ℝ) (R : ℕ) (C M : ℝ) : Prop where
  measurable : ∀ y, Measurable (Z y)
  integrable : ∀ y, Integrable (Z y) μ
  tail : ∀ y, Tests.Tail μ (Z y) M
  range : RangeBound μ Z R
  classes : ∃ B, ∀ i : Junction.Class R, Grid μ (Savings.grid Z i) B C M

omit [IsProbabilityMeasure μ] in
theorem Regular.pos (h : Regular μ Z R C M) : 0 < C := by
  obtain ⟨_,he⟩ := h.classes
  exact (he (0,0)).positive

def share (d η : ℝ) := d*η/8

omit [IsProbabilityMeasure μ] in
theorem quarter_bound {X : Ω → ℝ} (hi : Integrable X μ) (hx : ∀ ω, 0 ≤ X ω)
    (hn : 0 < N) (hd : 0 < d) (he : (∫ ω, X ω ∂μ) ≤ share d η*N) :
    μ.real {ω | d*N/2 ≤ X ω} ≤ η/4 := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < d*N/2)
  apply (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hx) hi _).trans
  exact he.trans_eq (by unfold share; ring)

theorem Regular.error_prob (h : Regular μ Z R C M) (hc : Cutoff μ Z A H δ r)
    (hA : 0 < A) (hδ : 0 < δ) (hM : 0 ≤ M) (hH : H = U*W) (hu : 0 < U) (hw : 0 < W)
    (h₁ : (b:ℝ)*G*(2*M)/U ≤ share d η/2)
    (h₂ : 24*b*(R+1:ℝ)^2*((D*N:ℕ)+1:ℝ)*mass δ A ≤ share d η/2*N)
    {S : Finset Point} (hs : (S.card:ℝ) ≤ G*W*N) (hn : 0 < N) (hd : 0 < d) :
    μ.real {ω | d*N/2 ≤ errorCost Z A r H S 0 (D*N) b ω} ≤ η/4 := by
  subst H
  obtain ⟨hi,he⟩ := hc.error_mean hA hδ h.measurable h.range h.tail h.integrable
    hM (mul_pos hu hw) S 0 (D*N) b
  apply quarter_bound hi (error_nonneg (mul_pos hu hw)) hn hd
  exact he.trans ((add_le_add (tube_rate hM hu hw h₁ hs) h₂).trans_eq (by ring))

omit [MeasurableSpace Ω] in
theorem signed_nonneg {g : Signs k → ℝ → ℝ} (hf : 1 ≤ F) (ω : Ω) :
    0 ≤ signedMax Z A r g τ ((N:ℝ)/F^2) (2*N) 0 0 (D*N) b ω := by
  rw [signedMax,Finset.sup'_apply]
  apply le_trans _ (Finset.le_sup' _ (Finset.mem_univ (fun _ => true)))
  exact swept_nonneg (by positivity) (by positivity) (fun y => band_nonneg (Nat.cast_nonneg _) _ _)

theorem Regular.sign_prob (h : Regular μ Z R C M)
    (hA : 0 < A) (hr : 0 < r) (hf : 1 ≤ F) (hK : 0 < K)
    (hτ : 0 ≤ τ) (hd : 0 < d) (hη : 0 < η)
    (h₁ : 3*leading R b C/F ≤ share d η/4)
    (h₂ : 2*factor R b/K ≤ share d η/4)
    (h₃ : 2*lowerOrder R b ⌊F⌋₊ τ a C M*(D+1:ℝ)/A ≤ share d η/4) :
    ∀ᶠ N : ℕ in atTop, ∀ (k : ℕ) (g : Signs k → ℝ → ℝ),
      (k:ℝ) ≤ 1 + N / ((K:ℝ)*r) → (∀ σ, LipschitzWith a (g σ)) →
      μ.real {ω | d*N/2 ≤ signedMax Z A r g τ ((N:ℝ)/F^2) (2*N) 0 0 (D*N) b ω} ≤ η/4 := by
  have hs : 0 < share d η := by unfold share; positivity
  have hp := lowerOrder_nonneg R b ⌊F⌋₊ hτ a h.pos M
  obtain ⟨_,hg⟩ := h.classes
  filter_upwards [eventually_ge_atTop 1,fixed_rate (B := factor R b) hp hs D hA h₃ r]
    with N hn ht k g hk hl
  obtain ⟨hi,he⟩ := sign_mean hg h.measurable (Nat.cast_pos.mpr hr) hf hτ hl
    (Nat.cast_pos.mpr hA) (by positivity : 0 ≤ (N:ℝ)/F^2) (by positivity : 0 ≤ 2*(N:ℝ))
    0 0 (D*N) b
  apply quarter_bound hi (signed_nonneg hf) hn hd
  apply he.trans
  linarith only [ht,scale_rate hf h₁ N,sign_rate (factor_nonneg _ _) hK hr h₂ hk]

end
end KPZ.Trace
