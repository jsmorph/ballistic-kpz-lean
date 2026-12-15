module

public import KPZ.Drift.SecondDifference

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

private theorem horizon (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a)
    (hK : 1 ≤ K) : ∃ n : ℕ, 0 < (n:ℝ) ∧ 4*K*a ≤ n*b ∧ (n:ℝ)*b ≤ (4*K+1)*a := by
  have hk := zero_lt_one.trans_le hK
  have ht := Nat.le_ceil (4*K*a/b)
  refine ⟨_,lt_of_lt_of_le (by positivity) ht,(div_le_iff₀ hb).mp ht,?_⟩
  have hh := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one
    (by positivity : 0 ≤ 4*K*a/b)).le hb.le
  rw [add_mul,div_mul_cancel₀ _ hb.ne',one_mul] at hh
  linarith

private theorem height_cube (ha : 0 < a) (hb : 0 < b) (ht : 0 < q) (hc : 0 < c)
    (hV : 0 < V) (hD : 0 < D) (hn : 0 < z) (hz : z*b ≤ M*a)
    (h₁ : c*a^2 ≤ (V:ℝ)*b) (h₂ : z*b/2 ≤ z^2*(D*q)) :
    a^3 ≤ 2*M*D*((V:ℝ)/c)^2*q := by
  have hv := NNReal.coe_pos.mpr hV
  have h₃ : b ≤ 2*z*D*q := by
    apply le_of_mul_le_mul_left _ hn
    linarith only [h₂]
  have h₄ : a^2 ≤ V/c*b := by
    rw [div_mul_eq_mul_div,le_div_iff₀' hc]
    exact h₁
  have h₅ := mul_le_mul_of_nonneg_right h₃ hb.le
  have h₆ : b^2 ≤ 2*M*D*q*a := by
    linarith only [h₅,mul_le_mul_of_nonneg_right hz (mul_pos hD ht).le]
  apply le_of_mul_le_mul_right _ ha
  have h₇ := pow_le_pow_left₀ (sq_nonneg _) h₄ 2
  linarith only [h₇,mul_le_mul_of_nonneg_left h₆ (sq_nonneg ((V:ℝ)/c))]

/-- Clipped second differences are bounded by the true response to a unit
slope.  At slopes up to order a/b a bounded density comparison suffices
on the event with a central upper bound and competitors at both sides. -/
theorem cubic (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν)
    (h : Brownian.Law σ V) (hV : 0 < V) (hj : LinearCurrent σ ν j) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : Time, τ.val ≤ 1 → (A₀ τ)^3 ≤ C*τ.val := by
  obtain ⟨K,hK,hg⟩ := options hρ hl
  obtain ⟨c,_,hc,_,hw⟩ := scale_window hρ hl h
  let M := 4*K+1
  have hM : 0 < M := by unfold M;linarith
  let E := exp (M*(K+2*M)/c)
  let D := E*(|j 1+j (-1)-2*j 0|+1)
  have hE : 0 < E := exp_pos _
  have hD : 0 < D := by unfold D;positivity
  have hv := NNReal.coe_pos.mpr hV
  refine ⟨2*M*D*((V:ℝ)/c)^2,by positivity,fun τ ht => ?_⟩
  have ha := hl.height_pos τ
  have hb := hl.width_pos τ
  have htt : 0 < τ.val := τ.property
  have hba := hl.compare τ unitTime ht
  rw [hl.height_unit,hl.width_unit,div_le_div_iff₀ ha hb,one_mul,one_mul] at hba
  obtain ⟨n,hn,h₁,h₂⟩ := horizon ha hb hba hK
  obtain ⟨G,hm,hG,hg⟩ := hg τ
  apply height_cube ha hb htt hc hV hD hn h₂ (hw τ).1
  apply (truncation_lower hρ hl hb hn.le h₁ hm hG hg).trans
  apply discrete
  intro p hp
  have hp' : |p| * W₀ τ ≤ M*A₀ τ := (mul_le_mul_of_nonneg_right hp hb.le).trans h₂
  rw [truncated_diff hρ hl]
  apply le_trans (reweight hρ hl h hV ha hb hc hK hM (hw τ).1 hp' hm
    (fun w hw => (hg w hw).difference) τ)
  rw [response_mean hρ hl hj]
  change E*_ ≤ E*(|_|+1)*_
  rw [mul_assoc E,mul_comm _ τ.val]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) htt.le) hE.le

end Parabola

end
end KPZ.Drift
