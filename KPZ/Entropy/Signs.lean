module

public import KPZ.Entropy.Compression
public import KPZ.Entropy.Truncation

@[expose] public section

namespace KPZ.Savings

open Penalty Comparison Junction KPZ.Lattice Entropy MeasureTheory ProbabilityTheory
noncomputable section

open scoped NNReal

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : Point → Ω → ℝ} {A B C M : ℝ} {s : Finset ι}

variable {F τ u v r K N : ℝ} {H : ℝ≥0} {R k : ℕ}

abbrev Signs (k : ℕ) := Fin k → Bool

theorem log_signs (k : ℕ) : Real.log (Fintype.card (Signs k)) ≤ k := by
  simp only [Signs,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,
    Nat.cast_ofNat,Real.log_pow]
  simpa using mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 1 by
    linarith only [Real.log_two_lt_d9]) (Nat.cast_nonneg (α := ℝ) k)

def signedMax (Z : Point → Ω → ℝ) (A r : ℝ) (g : Signs k → ℝ → ℝ) (τ u v : ℝ)
    (p : Corner) (z : Point) (L b : ℕ) :=
  Finset.univ.sup' Finset.univ_nonempty (fun σ ω =>
    swept (coords true (g σ)) τ p u v z L b (fun y => band A (2*r) (Z y ω)))

theorem sign_mean (h : ∀ i : Junction.Class R, Grid μ (grid Z i) B C M)
    (hm : ∀ y, Measurable (Z y)) (hr : 0 < r) (hF : 1 ≤ F) (hτ : 0 ≤ τ)
    {g : Signs k → ℝ → ℝ} (hg : ∀ σ, LipschitzWith H (g σ))
    (hA : 0 < A) (hu : 0 ≤ u) (hv : 0 ≤ v) (p : Corner) (z : Point) (L b : ℕ) :
    Integrable (signedMax Z A r g τ u v p z L b) μ ∧
    (∫ ω, signedMax Z A r g τ u v p z L b ω ∂μ) ≤
      leading R b C * (F*u+v/F) + lowerOrder R b ⌊F⌋₊ τ H C M * (1+(L+1)/(A/2)) +
      factor R b * (2*r*k) := by
  let Y (y : Point) := band A (2*r) ∘ Z y
  have hD : 0 < 2*r := by positivity
  have hi (i : Junction.Class R) : Grid μ (grid Y i) (2*r) C M := (h i).band hA hD
  have he := compression_choices hi (fun y => (measurable_band _ _).comp (hm y))
    (fun _ _ => band_nonneg hA.le _ _) hD (Finset.univ_nonempty (α := Signs k)) hF hτ
    (fun σ _ => hg σ) (show 0 < A/2 by positivity) hu hv true (fun _ => p) z L b
  have eq : Finset.univ.sup' Finset.univ_nonempty
      (sweep Y (A/2) true g τ (fun _ => p) u v z L b) = signedMax Z A r g τ u v p z L b := by
    unfold signedMax
    congr 1
    funext σ ω
    simp only [sweep, Y, Function.comp_apply, band_high hA]
  rw [eq,Finset.card_univ] at he
  exact ⟨he.1,he.2.trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (log_signs _) hD.le) (factor_nonneg _ _)) _)⟩

end
end KPZ.Savings
