module

public import KPZ.GapMove.Parameter
public import KPZ.ThreeJump.Limit

@[expose] public section

namespace KPZ.GapMove

open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Set Jump Comparison.Endpoint

variable {ν P Q : FieldLaw} {σ : LineLaw} {τ : Time}
  {a b c d e l p q r s t u v x y z g δ ε M B C : ℝ} {i j k L N : ℕ}

theorem proposition_35_2 (hp : Normalized σ P) (hq : Normalized σ Q)
    (hs : Spatial.OutputBound σ P) (hs' : Spatial.OutputBound σ Q) (B n : ℝ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ hh : 0 < h, ∀ l z b c : ℝ,
      l ≤ z → b-z = h^((3:ℝ)/5) → b ≤ c → c-b ≤ 2*h^(-B) →
        Near ((source σ P ⟨h,hh⟩ l).map (cut l z b c))
          ((source σ Q ⟨h,hh⟩ l).map (cut l z b c)) (h^n) := by
  filter_upwards [diverges.eventually (cut_rate hp hq hs hs' (⌈30*B⌉₊+1) (⌈30*n⌉₊+1)),
    diverges.eventually_ge_atTop 10] with h hr ht hh l z b c hl hz hb hc
  rw [← buffer_eq hh] at hz
  have ht₀ : 0 < parameter h := by linarith
  have hh' : c-b ≤ (parameter h)^(⌈30*B⌉₊+1) := by
    rw [pow_succ,mul_comm]
    exact hc.trans (mul_le_mul (by linarith) (polynomial hh ht B) (by positivity) ht₀.le)
  refine (hr _ (scaled hh) l z b c hl hz hb hh').mono (le_trans ?_ (power_error hh ht n))
  exact le_mul_of_one_le_left (by positivity) (by norm_num)

/-- For each error order the bound is uniform over the conditional input kernels.
The uniform difference bound is 3 √g log²(1/h) with g = h^(3/5). -/
theorem lemma_35_3 (hp : Normalized σ P) (hq : Normalized σ Q)
    (hs : Spatial.OutputBound σ P) (hs' : Spatial.OutputBound σ Q)
    (ha : Flat.Adjoint σ Q) (B n : ℝ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ hh : 0 < h, ∀ M : ℝ, 2 ≤ M → M ≤ h^(-B)/4 →
      Estimate σ P Q ⟨h,hh⟩ M (h^((3:ℝ)/5)) (h^n) := by
  filter_upwards [diverges.eventually (at_scale hp hq hs hs' ha ⌈30*B⌉₊ (⌈30*n⌉₊+1)),
    diverges.eventually_ge_atTop 10] with h hr ht hh M hM hm
  rw [← buffer_eq hh]
  exact hr _ (scaled hh) M hM ((show 4*M ≤ h^(-B) by linarith).trans (polynomial hh ht B))
    _ (power_error hh ht n)

theorem reference {W A W' A' : ℝ≥0 → ℝ} (hp : JointLimit P W A) (hq : JointLimit Q W' A')
    (hb : Brownian.Law σ 2) (B n : ℝ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ hh : 0 < h, ∀ M : ℝ, 2 ≤ M → M ≤ h^(-B)/4 →
      Estimate σ P Q ⟨h,hh⟩ M (h^((3:ℝ)/5)) (h^n) := by
  obtain ⟨hn,hs,_⟩ := ThreeJump.limit_assumptions hp hb
  obtain ⟨hn',hs',ha⟩ := ThreeJump.limit_assumptions hq hb
  exact lemma_35_3 hn hn' hs hs' ha B n

end
end KPZ.GapMove
