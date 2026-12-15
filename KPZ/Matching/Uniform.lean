module

public import KPZ.Matching.Depth

@[expose] public section

namespace KPZ.Matching

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Response Response.Coordinates Response.Coordinates.Band
open Response.Coordinates.Geometry

open ShortRows

namespace Bounds

variable {μ : Modulus} {ξ ξ' w₀ : ℝ} {d ℓ : ℕ} {S : Set ℝ} {w : Window}

abbrev OneTrial (A : Small μ ξ ξ' w₀) (S : Set ℝ) (w : Window) (ℓ : ℕ) (k C p : ℝ) :=
  ShortRows.Trial (Band.cuts S) (B μ-1) (δ μ ξ) (H μ) A.e (exp (-k)) C p ℓ w

structure Uniform (A : Small μ ξ ξ' w₀) (d : ℕ) (k : ℝ) where
  C : ℝ
  p : ℝ
  threshold : ℕ
  large : 0 < C
  positive : 0 < p
  exists_trial : ∀ ⦃ℓ : ℕ⦄, threshold ≤ ℓ → d ≤ ℓ →
    ∀ ⦃S : Set ℝ⦄, S.Countable → (∀ q : ℚ, (q:ℝ) ∈ S) →
    ∀ ⦃w : Window⦄, w.radius = 2^ℓ → w.height = 2^(ℓ-d) →
    w.width = ⌊D μ*spatialWidth (2^ℓ)⌋₊ → w.gate = ⌊w₀*spatialWidth (2^ℓ)⌋₊ →
      Level A S w d ℓ ∧ Nonempty (OneTrial A S w ℓ k C p)

theorem uniform (A : Small μ ξ ξ' w₀) (k : ℝ) (hd : ratio d ≤ A.e) :
    Nonempty (Uniform A d k) := by
  have hδ := δ_range μ (A.ξ_pos.trans_le A.ξ_le) A.ξ_small
  obtain ⟨C,p,hC,hp,hu⟩ := short_rows (show 2 ≤ B μ-1 from by linarith only [B_ge μ])
    hδ.1 hδ.2 (B_H μ) A.pos A.gap (exp_pos (-k))
  obtain ⟨l₀,hl⟩ := eventually_atTop.1 (hu.and ((ample d).and (eventually_ge_atTop 1)))
  refine ⟨⟨C,p,l₀,zero_lt_one.trans_le hC,hp,?_⟩⟩
  intro l hl' hd' S hS hr w hw hh hW hG
  obtain ⟨hu',⟨h₁,h₂⟩,h₃⟩ := hl l hl'
  refine ⟨⟨hd,hS,hr,h₁,h₂,h₃,hd',hw,hh,hW,hG⟩,hu' w hw ?_
    (Band.cuts S) ?_ (Band.cuts_countable hS) (Annulus.sampled hS)⟩
  · rw [hW,sub_add_cancel]
    exact Nat.floor_mono (mul_le_mul_of_nonneg_right (B_D μ)
      (spatialWidth_pos (show (0:ℝ≥0) < 2^l by positivity)).le)
  · intro i
    simpa using Band.subset_cuts S (hr i)

end Bounds

end
end KPZ.Matching
