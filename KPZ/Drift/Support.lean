module

public import KPZ.Drift.Symmetric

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

theorem means_convex (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν)
    (hj : LinearCurrent σ ν j) : ConvexOn ℝ univ j := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb he
  simp only [smul_eq_mul]
  have hm (p : ℝ) : j p =
      ∫ w, gain unitTime (linearDrift p) 0 w ∂(σ.prod ν : Measure Pair) := by
    rw [hj,show unitTime.val = 1 from rfl,one_mul]
  have hi (p : ℝ) := (linear_memLp hρ hl unitTime p).integrable (by norm_num)
  rw [hm,hm x,hm y,← integral_const_mul,← integral_const_mul,← integral_add
    ((hi x).const_mul _) ((hi y).const_mul _)]
  apply integral_mono_ae (hi _) (((hi x).const_mul _).add ((hi y).const_mul _))
  filter_upwards [stable hρ hl unitTime] with w hw
  obtain ⟨z,hz⟩ := (hw.linear_max (a*x+b*y)).1
  dsimp only at hz
  have h₁ := mul_le_mul_of_nonneg_left ((hw.linear_max x).2 (mem_range_self z)) ha
  have h₂ := mul_le_mul_of_nonneg_left ((hw.linear_max y).2 (mem_range_self z)) hb
  have hv : (a+b)*payoff unitTime w z = 1*payoff unitTime w z := by rw [he]
  simp only [Pi.add_apply]
  linarith only [hz,h₁,h₂,hv]

theorem large (hl : Converges ρ κ A₀ W₀ σ ν) (M : ℝ) :
    ∃ s : Time, unitTime ≤ s ∧ M*A₀ s < W₀ s := by
  obtain ⟨c,_,η,hc,_,hη,h⟩ := hl.scales
  obtain ⟨t,ht,he⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((tendsto_rpow_atTop hη).eventually_gt_atTop (M/c))).exists
  let s : Time := ⟨t,zero_lt_one.trans_le ht⟩
  have h₁ := (h unitTime s ht).2.2.1
  rw [hl.width_unit,hl.height_unit,div_one,div_one,show unitTime.val = 1 from rfl,div_one] at h₁
  exact ⟨s,ht,lt_of_lt_of_le
    (mul_lt_mul_of_pos_right ((div_lt_iff₀' hc).mp he) (hl.height_pos s)) h₁⟩

theorem expectation (hl : Converges ρ κ A₀ W₀ σ ν)
    {X : Time → Pair → ℝ} (hX : ∀ τ, Measurable (X τ))
    (hi : ∀ τ, Integrable (X τ) (σ.prod ν : Measure Pair))
    (hm : ∀ τ : Time, (∫ w, X τ w ∂(σ.prod ν : Measure Pair)) = τ.val*z)
    (hC : 0 < C) (p : ℝ)
    (h : ∀ s τ : Time, unitTime ≤ s → τ.val = W₀ s → ∀ u : ℝ, 1 ≤ u →
      Except (σ.prod ν : Measure Pair) (C*exp (-u))
        (fun w => X τ w ≤ τ.val*M+C*A₀ s*u^p)) :
    z ≤ M := by
  obtain ⟨D,_,hD⟩ := Fields.norms_of_exponential (μ := (σ.prod ν : Measure Pair))
    (p := 1) le_rfl (by norm_num) hC p
  by_contra! hz
  have hz' := sub_pos.mpr hz
  obtain ⟨s,hs,h₁⟩ := large hl (D/(z-M))
  let τ : Time := ⟨W₀ s,hl.width_pos s⟩
  let Z (w : Pair) := max 0 (X τ w-τ.val*M)
  have h₂ : Response.NormBound (σ.prod ν : Measure Pair) Z 1 (D*A₀ s) := by
    have hZ : Measurable Z := measurable_const.max ((hX _).sub measurable_const)
    apply hD (hl.height_pos s) hZ
    intro u hu
    have ha := hl.height_pos s
    have hu' := zero_lt_one.trans_le hu
    apply le_trans _ (h s τ hs rfl u hu)
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro w hw hw'
    change C*A₀ s*u^p < |Z w| at hw
    rw [abs_of_nonneg (le_max_left _ _ : 0 ≤ Z w)] at hw
    exact hw.not_ge (max_le (by positivity) (by linarith))
  have h₃ : (∫ w, X τ w - τ.val*M ∂(σ.prod ν : Measure Pair)) ≤ D*A₀ s :=
    (integral_mono ((hi τ).sub (integrable_const _)) (h₂.finite.integrable le_rfl)
      (fun _ => le_max_right _ _)).trans ((le_abs_self _).trans (h₂.mean le_rfl))
  rw [integral_sub (hi _) (integrable_const _),hm,integral_const,probReal_univ,one_smul,
    show τ.val = W₀ s from rfl] at h₃
  rw [div_mul_eq_mul_div,div_lt_iff₀ hz'] at h₁
  linarith

theorem width_time (hl : Converges ρ κ A₀ W₀ σ ν)
    {s τ : Time} (hs : unitTime ≤ s) (hτ : τ.val = W₀ s) :
    A₀ τ ≤ A₀ s ∧ A₀ s ≤ τ.val := by
  have hw := (Profiles.width.limits hl.large hl.space).2.2.2 _ _ hs
  rw [hl.width_unit,show unitTime.val = 1 from rfl,one_mul,mul_one] at hw
  have hh := hl.compare _ _ hs
  rw [hl.height_unit,hl.width_unit,div_one,div_one] at hh
  exact ⟨hl.height_mono (show τ.val ≤ s.val from hτ.le.trans hw),hh.trans_eq hτ.symm⟩

end Parabola

end
end KPZ.Drift
