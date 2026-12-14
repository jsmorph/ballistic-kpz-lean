module

public import KPZ.Response.IndependentEndpoints

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Calibration ProbabilityTheory

variable {N n ℓ R r : ℕ} {s A B K : ℝ}

private theorem mixing_radius (hg : BetaGrowth) (hN : 1 ≤ N) (hℓ : 0 < ℓ)
    (hs : 4*(N+2) ≤ s) (hr : s^4 = r) :
    ∃ n R : ℕ, N ≤ n ∧ 2*R < r*ℓ ∧ s^2*ℓ ≤ spatialWidth n ∧
      spatialWidth n ≤ (N+2)*(s^2*ℓ) ∧ s*spatialWidth n ≤ R := by
  have h₁ : 1 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have h₂ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ h₁ (n := 2))
    (by exact_mod_cast hℓ : (1:ℝ) ≤ ℓ)
  obtain ⟨n,hn,h₃,h₄⟩ := width_cut hg hN h₂
  let R := ⌈s*spatialWidth n⌉₊
  refine ⟨n,R,hn,?_,h₃,h₄,Nat.le_ceil _⟩
  have h₅ := one_le_mul_of_one_le_of_one_le h₁ (h₂.trans h₃)
  have h₆ : (R:ℝ) < 2*s*spatialWidth n := by
    have hR : (R:ℝ) < s*spatialWidth n + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have h₇ : 2*(R:ℝ) < (r:ℝ)*ℓ := by
    have hs' := zero_lt_one.trans_le h₁
    rw [← hr]
    calc
      _ < 4*s*spatialWidth n := by linarith
      _ ≤ 4*s*((N+2)*(s^2*ℓ)) := by gcongr
      _ = 4*(N+2)*(s^3*ℓ) := by ring
      _ ≤ s*(s^3*ℓ) := by gcongr
      _ = _ := by ring
  exact_mod_cast h₇

private theorem mixing_bound (hA : 0 < A) (hB : 0 < B) (hK : 0 < K)
    (hℓ : 0 < ℓ) (hs : 1 ≤ s) (h₁ : s^2*ℓ ≤ spatialWidth n)
    (h₂ : spatialWidth n ≤ (N+2)*(s^2*ℓ)) (h₃ : s*spatialWidth n ≤ R)
    (h₄ : beta n ^ 2 ≤ K * spatialWidth n) :
    4*((ℓ*(A*beta n/spatialWidth n) + 2*(B*beta n*(spatialWidth n/R)^2))/√(ℓ:ℝ)) ≤
      4*(A+2*B)*√(K*(N+2))*s⁻¹ := by
  let C := √(K*(N+2))
  have hC : 0 < C := by unfold C; positivity
  have hs' := zero_lt_one.trans_le hs
  have hw := lt_of_lt_of_le (by positivity) h₁
  have hr := (mul_pos hs' hw).trans_le h₃
  have ha := beta_pos (n:ℝ≥0)
  have hb : beta n ≤ C * (s * √(ℓ:ℝ)) := by
    apply (sq_le_sq₀ ha.le (by positivity)).mp
    unfold C
    rw [mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
    exact h₄.trans ((mul_le_mul_of_nonneg_left h₂ hK.le).trans_eq (by ring))
  have hl : spatialWidth n/R ≤ 1/s := by
    rw [div_le_div_iff₀ hr hs',one_mul,mul_comm]
    exact h₃
  calc
    _ ≤ 4*((ℓ*(A*(C*(s*√(ℓ:ℝ)))/(s^2*ℓ)) + 2*(B*(C*(s*√(ℓ:ℝ)))*(1/s)^2))/√(ℓ:ℝ)) := by
      gcongr
    _ = 4*(A+2*B)*C*s⁻¹ := by field_simp

variable {ρ : ProbabilityMeasure Equilibrium.Profile}

/-- Mixing at rate `r^(-1/4)` for bounded Lipschitz tests on pairs of increments
of length ℓ separated by at least rℓ. -/
theorem IntrinsicCoding.endpoint_mixing (h : IntrinsicCoding (stationaryLaw ρ))
    (hρ : StationarySlopes ρ) (hl : Localized (walkLaw 0)) (hg : BetaGrowth)
    (hK : 0 < K) (hk : ∀ᶠ n : ℕ in atTop, beta n ^ 2 ≤ K * spatialWidth n) :
    EndpointMixing (stationaryLaw ρ) := by
  obtain ⟨A,B,hA,hB,hh⟩ := coding_covariance hρ h hl
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and (hh.and hk))
  let M := max (8*((N:ℝ)+2)) (4*(A+2*B)*√(K*(N+2)))
  refine ⟨1/4,M,by norm_num,by unfold M; positivity,?_⟩
  intro ℓ r hℓ hr a b hab f hf
  let s := (r:ℝ)^(1/4:ℝ)
  have hs : 0 < s := by unfold s; positivity
  rw [rpow_neg (by positivity)]
  rcases le_or_gt (4*((N:ℝ)+2)) s with h₀|h₀
  · have hr' : s^4 = r := by
      unfold s
      rw [← rpow_mul_natCast (by positivity)]
      norm_num
    have h₁ : 1 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) N]
    obtain ⟨n,R,hn,hR,h₂,h₃,h₄⟩ := mixing_radius hg (hN N le_rfl).1 hℓ h₀ hr'
    have hw := (lt_of_lt_of_le (by positivity) h₂).le
    have hR' := (le_mul_of_one_le_left hw h₁).trans h₄
    obtain ⟨_,h₅,h₆⟩ := hN n hn
    have hab' : a+ℓ+R < b-R := by omega
    apply (h₅ R hR' ℓ hℓ a b hab' f hf).trans
    exact (mixing_bound hA hB hK hℓ h₁ h₂ h₃ h₄ h₆).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg.mpr hs.le))
  have hx (i) : NormBound (stationaryLaw ρ) (f ∘ increment i (i+ℓ)) 2 1 :=
    hf.norm ((measurable_walk _).sub (measurable_walk _))
  apply ((hx a).covariance (hx b)).trans
  rw [← div_eq_mul_inv,le_div_iff₀ hs]
  exact le_trans (by linarith : 2*1*1*s ≤ 8*(N+2)) (le_max_left _ _)

end Response

end
end KPZ
