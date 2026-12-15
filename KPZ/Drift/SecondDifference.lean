module

public import KPZ.Drift.Reweight

@[expose] public section

namespace KPZ.Drift

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Equilibrium Profiles Comparison.Endpoint Set KPZDirectedLandscape
open scoped Intrinsic

variable {ρ : ProbabilityMeasure Profile} {κ : ℕ → ℕ}
  {ν : FieldLaw} {σ : LineLaw} {A₀ W₀ : Curve} {τ : Time} {f g d : Line}
  {a b c C D K L M p q r u x y z δ ε η : ℝ} {A T : ℝ≥0} {w : Pair}

open ProbabilityTheory
variable {V : ℝ≥0}
variable {j : ℝ → ℝ} {n m : ℕ}

namespace Parabola

theorem discrete (G : ℝ → ℝ) (h : ∀ p : ℝ, |p| ≤ n → G (p+1)+G (p-1)-2*G p ≤ z) :
    G n + G (-(n:ℝ)) - 2*G 0 ≤ (n:ℝ)^2*z := by
  have hh (m : ℕ) (hm : m ≤ n) :
      G m + G (-(m:ℝ)) - 2*G 0 ≤ (m:ℝ)^2*z ∧
      G ((m:ℝ)+1) + G (-((m:ℝ)+1)) - G m - G (-(m:ℝ)) ≤ (2*(m:ℝ)+1)*z := by
    induction m with
    | zero =>
      have h₁ := h 0 (by simp)
      norm_num at h₁ ⊢
      constructor <;> linarith
    | succ m ih =>
      obtain ⟨h₁,h₂⟩ := ih (Nat.le_of_succ_le hm)
      have hm' : (m:ℝ)+1 ≤ n := by exact_mod_cast hm
      have hm₀ : 0 ≤ (m:ℝ)+1 := by positivity
      have h₃ := h (m+1) (by rw [abs_of_nonneg hm₀];exact hm')
      have h₄ := h (-(m+1)) (by rw [abs_neg,abs_of_nonneg hm₀];exact hm')
      rw [add_sub_cancel_right] at h₃
      rw [show -((m:ℝ)+1)+1 = -(m:ℝ) by ring,show -((m:ℝ)+1)-1 = -((m:ℝ)+1+1) by ring] at h₄
      rw [Nat.cast_succ]
      exact ⟨by linarith only [h₁,h₂],by linarith only [h₂,h₃,h₄]⟩
  exact (hh n le_rfl).1

def truncated (σ : LineLaw) (ν : FieldLaw) (τ : Time) (G : Set Pair) (b p : ℝ) :=
  ∫ w in G, gain τ (clip b p) 0 w ∂(σ.prod ν : Measure Pair)

variable {G : Set Pair}

theorem truncated_diff (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν)
    (τ : Time) (G : Set Pair) (b p q r : ℝ) :
    truncated σ ν τ G b p + truncated σ ν τ G b q - 2*truncated σ ν τ G b r =
      ∫ w in G, gain τ (clip b p) 0 w + gain τ (clip b q) 0 w - 2*gain τ (clip b r) 0 w
        ∂(σ.prod ν : Measure Pair) := by
  have hi (p : ℝ) := ((clip_memLp hρ hl τ b p).integrable (by norm_num)).restrict (s := G)
  rw [integral_sub (f := fun w => gain τ (clip b p) 0 w + gain τ (clip b q) 0 w) ((hi p).add (hi q)) ((hi r).const_mul _),integral_add (hi p) (hi q),
    integral_const_mul]
  rfl

theorem truncation_lower (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν)
    (hb : 0 < b) (hp : 0 ≤ p) (hK : 4*K*a ≤ p*b)
    (hm : MeasurableSet G) (hG : 1/2 ≤ (σ.prod ν : Measure Pair).real G)
    (hg : ∀ w ∈ G, Options τ a b K w) :
    p*b/2 ≤ truncated σ ν τ G b p + truncated σ ν τ G b (-p) - 2*truncated σ ν τ G b 0 := by
  have hi (q : ℝ) := ((clip_memLp hρ hl τ b q).integrable (by norm_num)).restrict (s := G)
  have ht : p*b/2 ≤ ∫ _w in G, p*b ∂(σ.prod ν : Measure Pair) := by
    rw [setIntegral_const,smul_eq_mul,div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (by rwa [one_div] at hG) (by positivity)
  rw [truncated_diff hρ hl]
  apply ht.trans
  apply integral_mono_ae (integrable_const _) (((hi p).add (hi (-p))).sub ((hi 0).const_mul 2))
  filter_upwards [ae_restrict_mem hm,ae_restrict_of_ae (stable hρ hl τ)] with w hw hs
  have h := hg w hw
  have hx := (hs.clip_max b p).2 (mem_range_self b)
  have hy := (hs.clip_max b (-p)).2 (mem_range_self (-b))
  have h₁ := (abs_of_pos hb)
  have h₂ := (abs_neg _).trans h₁
  rw [clip_inside h₁.le] at hx
  rw [clip_inside h₂.le] at hy
  change p*b ≤ gain τ (clip b p) 0 w + gain τ (clip b (-p)) 0 w - 2*gain τ (clip b 0) 0 w
  rw [clip_zero]
  linarith only [hx,hy,hK,h.sides b h₁,h.sides _ h₂,h.center]

theorem response_mean (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν)
    (hj : LinearCurrent σ ν j) (τ : Time) :
    (∫ w, response τ w ∂(σ.prod ν : Measure Pair)) = τ.val*(j 1+j (-1)-2*j 0) := by
  have hi (p : ℝ) := (linear_memLp hρ hl τ p).integrable (by norm_num)
  have hz := hj τ 0
  rw [linearDrift_zero] at hz
  unfold response
  rw [integral_sub (f := fun w => gain τ (linearDrift 1) 0 w + gain τ (linearDrift (-1)) 0 w)
    ((hi 1).add (hi (-1))) ((gain_zero_memLp hρ hl τ).integrable
    (by norm_num) |>.const_mul 2),integral_add (hi 1) (hi (-1)),integral_const_mul,
    hj,hj,hz]
  ring

end Parabola

end
end KPZ.Drift
