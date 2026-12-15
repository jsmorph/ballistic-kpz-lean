module

public import KPZ.Jump.Average.Cost

@[expose] public section

namespace KPZ.Jump

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Comparison.Endpoint Set
open ProbabilityTheory Spatial

variable {F : Passage} {ν : FieldLaw} {σ : LineLaw} {τ : Time} {w : Pair} {f g : Line}
  {a b c d e l p q r s t u v x y z α β δ ε η : ℝ}
  {B C D H K L M N Q R U X Y Z : ℝ} {A T V : ℝ≥0} {i j n m k : ℕ}
open Response (NormBound)

namespace Average

open Fixed

variable {P Q₀ : FieldLaw} {ρ : ProbabilityMeasure ℝ} {μ μ' : Measure Duo}
    {S T₀ : Set ℝ} {θ : Params}

variable [IsProbabilityMeasure μ]

theorem mixed_integral (θ : Params) (ρ : ProbabilityMeasure ℝ) (μ : Measure Duo)
    [IsProbabilityMeasure μ] (P Q : FieldLaw) (M : ℝ) (hs : IsCompact S) :
    (∫ w, mixed θ M S w ∂law ρ μ P Q) =
      mean θ ρ μ P Q (Icc (-M) M) (Icc (-M) M) - mean θ ρ μ P Q (Icc (-M) M) S -
      mean θ ρ μ P Q S (Icc (-M) M) + mean θ ρ μ P Q S S := by
  have he : IsCompact (Icc (-M) M) := isCompact_Icc
  have h₁ := integrable_probe θ he he (law ρ μ P Q)
  have h₂ := integrable_probe θ he hs (law ρ μ P Q)
  have h₃ := integrable_probe θ hs he (law ρ μ P Q)
  have h₄ := integrable_probe θ hs hs (law ρ μ P Q)
  unfold mixed mean
  have h₅ := h₁.sub h₂
  have h₆ := h₅.sub h₃
  simp only [Pi.sub_def] at h₅ h₆
  rw [integral_add h₆ h₄,integral_sub h₅ h₃,integral_sub h₁ h₂]

theorem Estimates.difference (h : Estimates θ σ P Q₀ ρ u K M)
    (hs : Cut M (gapSize u) x S)
    (hr : Except μ (10*error u) (Regular M (gapSize u) (fluct u)))
    (hm : Marginal μ (base σ Q₀ τ M) univ T₀ (error u)) :
    ‖mean θ ρ μ P Q₀ (Icc (-M) M) (Icc (-M) M) - mean θ ρ μ P Q₀ (Icc (-M) M) S -
      mean θ ρ μ P Q₀ S (Icc (-M) M) + mean θ ρ μ P Q₀ S S‖ ≤
        loss θ u (weight θ σ P u M x) := by
  rw [← mixed_integral _ _ _ _ _ _ hs.compact,loss,show 48*error u = 4*(12*error u) by ring]
  have ha := avoid (θ := θ) h.brownian hm (h.average x) P
  have hδ := (fluct_pos h.positive).le
  have hh := sensitivity_nonneg θ
  exact rare_integral (by norm_num : 0 ≤ (4:ℝ)) (by positivity) (h.stable hr)
    ha (mixed_norm θ M S) (fun _ hw => hw.mixed_norm hs hδ)
    (fun _ hw => hw.mixed_zero hs hδ)

theorem compare_four {a b c d a' b' c' d' : ℂ}
    (h : ‖a-b-c+d‖ ≤ δ) (h' : ‖a'-b'-c'+d'‖ ≤ δ)
    (hb : ‖b-b'‖ ≤ 2*(6*ε)) (hc : ‖c-c'‖ ≤ 2*(6*ε))
    (hd : ‖d-d'‖ ≤ 2*(6*ε)) :
    ‖a-a'‖ ≤ 36*ε + 2*δ := by
  have he : a-a' = (((a-b-c+d)-(a'-b'-c'+d'))+(b-b'))+(c-c')-(d-d') := by ring
  have h₁ := (norm_sub_le _ _).trans (add_le_add h h')
  have h₂ := (norm_add_le _ _).trans (add_le_add h₁ hb)
  have h₃ := (norm_add_le _ _).trans (add_le_add h₂ hc)
  rw [he]
  exact ((norm_sub_le _ _).trans (add_le_add h₃ hd)).trans_eq (by ring)

end Average

end
end KPZ.Jump
