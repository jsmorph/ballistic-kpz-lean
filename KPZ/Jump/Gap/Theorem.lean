module

public import KPZ.Jump.Gap.Rate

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

variable {P Q₀ : FieldLaw}

theorem Uniform.gap (h : Uniform σ ν τ (Jump.short t) δ K) (ht : 2 ≤ t)
    (hl : l ≤ z) (hz : b-z = buffer t) (ha : b-a = Jump.short t) (hbc : b ≤ c)
    {φ : Data → ℝ} (hφ : Test 1 φ) :
    |(∫ w, φ (data l z b c (Jump.step τ w)) ∂(σ.prod ν : Measure Pair)) -
      smoothed σ ν τ t a b c (average σ l z φ)| ≤ 8*δ^2 := by
  rw [← independent_mean _ _ _ _ _ ht hz ha hφ]
  exact h.independent hl (by linarith only [hz,ha,h.length,buffer_short ht]) ha hbc hφ

/-- The law of the left input and right output modulo a common vertical shift
agrees up to every power of the step size, uniformly over measurable tests. -/
theorem gap (h : Normalized σ P) (h' : Normalized σ Q₀)
    (hs : Spatial.OutputBound σ P) (hs' : Spatial.OutputBound σ Q₀) (L N : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ τ : Time, AtScale t τ → ∀ l z b c : ℝ,
      l ≤ z → b-z = buffer t → b ≤ c → c-b ≤ t^L → ∀ φ : Data → ℝ, Test 1 φ →
      |(∫ w, φ (data l z b c (step τ w)) ∂(σ.prod P : Measure Pair)) -
        ∫ w, φ (data l z b c (step τ w)) ∂(σ.prod Q₀ : Measure Pair)| ≤ 1/t^N := by
  obtain ⟨_,_,h₁⟩ := at_scale h hs
  obtain ⟨_,_,h₂⟩ := at_scale h' hs'
  filter_upwards [h₁ (N+1),h₂ (N+1),smoothed_rate h h' hs hs' L (N+1),
    absorb 17 N,eventually_ge_atTop (2:ℝ)]
    with t h₁ h₂ hm ht ht' τ hτ l z b c hl hz hb hc φ hφ
  let a := b-Jump.short t
  have ha : b-a = Jump.short t := sub_sub_cancel _ _
  have he := (h₂ τ hτ).gap ht' hl hz ha hb hφ
  rw [abs_sub_comm] at he
  have hd := (h₁ τ hτ).error
  have hd' : 1/t^(N+1) ≤ 1 := (one_div_le_one_div_of_le zero_lt_one
    (one_le_pow₀ (by linarith : 1 ≤ t))).trans (by norm_num)
  exact (abs_sub_le _ _ _).trans ((add_le_add ((h₁ τ hτ).gap ht' hl hz ha hb hφ)
    ((abs_sub_le _ _ _).trans (add_le_add
      (hm τ hτ a b c ha hb hc _ (hφ.average σ l z)) he))).trans
      (by linarith only [ht,mul_le_of_le_one_right hd.le hd']))

end
end KPZ.Jump
