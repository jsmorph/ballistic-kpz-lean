module

public import KPZ.RoadLower.Calm

@[expose] public section

namespace KPZ.RoadLower

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real PressureBlocks PressureBlocks.Dyad
open scoped Witness

variable {α a b c p q s t u : ℝ} {i j k m n r N R Λ : ℕ}
  {x y z w : ℤ} {D : Box}

open Penalty Road Barrier

variable {h l : ℤ} {Z : Environment} {X : ℤ → ℤ} {B : Block n}

variable {θ C : ℝ} {d e l₀ : ℤ}
open scoped Classical

open ProbabilityTheory
variable {ω η : Inputs}

def ManyEstimate (α M : ℝ) (i : ℕ) :=
  let A := amplitude α i
  let W := Dyad.radius α i
  ∀ Λ : ℕ, 0 < Λ → 0 ≤ Penalty.v Λ → |speed-Penalty.v Λ| * 2^i ≤ 1 →
  ∀ k r : ℕ, 1 ≤ k → r ≤ Dyad.duration i → M*A*k ≤ Λ →
  let m := Dyad.duration i*Λ^10
  let n := k*m+r*Λ^10
  ∀ D : Box, (n:ℝ)*D.card*density Λ ≤ (Λ:ℝ)/4 →
  ∀ (h : ℤ) (X : Inputs → ℤ → ℤ),
    (∀ ω i, |X ω (i+1)-X ω i| ≤ 1) →
    (∀ ω i, h ≤ i → i < h+n → X ω i ∈ D) →
    (∀ ω, |(X ω h:ℝ)| ≤ 500*k*W) →
    Integrable (fun ω => travel Λ ω.1 (X ω) h n) (inputs Λ) →
    (∫ ω, travel Λ ω.1 (X ω) h n ∂inputs Λ) ≤ 25*A*k →
    ∃ F : Set Inputs, MeasurableSet F ∧ 3/4 ≤ (inputs Λ).real F ∧
      ∀ᵐ ω ∂inputs Λ, ω ∈ F →
        Many m k h (fun l => Moderate Λ (M*W) (M*A) ω.1 (X ω) l m)

theorem panel_estimate (A : Setup α) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ i : ℕ in atTop, ManyEstimate α M i := by
  obtain ⟨C,c,hC,hc,h⟩ := panels A
  let b := limit C c 1000
  have hb := limit_pos hC c (by norm_num : (0:ℝ) ≤ 1000)
  let M := b/c+1+b
  have hb' : b ≤ M := le_add_of_nonneg_left (by unfold b; positivity)
  have hM : 1 ≤ M := by unfold M b; linarith only [hb,div_pos hb hc]
  refine ⟨M,hM,?_⟩
  filter_upwards [h,(radius_large A.alpha A.half).eventually_ge_atTop 2,
    (amplitude_large A.alpha).eventually_ge_atTop 4] with i hi hw ha
  intro Λ hΛ hv hs k r hk hr hΛ' m n D hd l X hu hx hX hint hq
  let w := ⌊Dyad.radius α i⌋
  have hw₁ : Dyad.radius α i/2 ≤ (w:ℝ) := by
    linarith only [hw,Int.lt_floor_add_one (Dyad.radius α i)]
  have hw₂ : (w:ℝ) ≤ Dyad.radius α i := Int.floor_le _
  let H := hi Λ hΛ hs w hw₁ hw₂ r hr
  have h₁ : limit C c 1000*k ≤ (4/amplitude α i)*((Λ:ℝ)/2) := by
    have hp := amplitude_pos α i
    rw [div_mul_eq_mul_div,le_div_iff₀ hp]
    have he := mul_le_mul_of_nonneg_right hb' (mul_pos hp (Nat.cast_pos.mpr hk)).le
    change M*amplitude α i*k ≤ Λ at hΛ'
    unfold b at he
    linarith only [he,hΛ',Nat.cast_nonneg (α := ℝ) Λ]
  have h₂ (ω) : |(X ω l:ℝ)| ≤ 1000*k*w := by
    apply (hX ω).trans
    linarith only [mul_le_mul_of_nonneg_left hw₁ (Nat.cast_nonneg (α := ℝ) k)]
  have hp := amplitude_pos α i
  obtain ⟨F,hF,hf,hh⟩ := H.many hΛ hv (by positivity) ((div_le_one hp).mpr ha) hk
    (by norm_num : (0:ℝ) ≤ 1000) h₁ hd l X hu hx h₂ hint (by
      rw [div_mul_eq_mul_div,div_le_iff₀ hp]
      linarith only [hq])
  refine ⟨F,hF,hf,?_⟩
  filter_upwards [hh] with ω hω hf'
  exact (hω hf').mono (fun _ hi => moderate_of_calm hi hp hw₂ H.step
    (by change b/c+1 ≤ M; unfold M; exact le_add_of_nonneg_right hb.le)
    (by change b ≤ 4*M; linarith) (by linarith))

end
end KPZ.RoadLower
