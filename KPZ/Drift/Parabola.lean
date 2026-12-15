module

public import KPZ.Drift.Quadratic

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
variable {j : ℝ → ℝ}

def squareCost : Line := ⟨fun x => x^2,by fun_prop⟩

@[simp] theorem squareCost_apply (x : ℝ) : squareCost x = x^2 := rfl

theorem cost_quadratic (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν)
    (h : Brownian.Law σ V) (hV : 0 < V) (hj : LinearCurrent σ ν j) :
    CostLimit κ squareCost := by
  apply tendsto_def.mpr
  intro S hS
  change ∀ᶠ i in atTop, cost (κ i) ∈ S
  by_contra he
  choose m hm hs using frequently_atTop.mp (not_eventually.mp he)
  have ht : Tendsto m atTop atTop := tendsto_atTop_mono hm tendsto_id
  have hl' : Converges ρ (κ ∘ m) A₀ W₀ σ ν :=
    ⟨hl.large.comp ht,hl.height.comp ht,hl.space.comp ht,hl.profile.comp ht,hl.kernel.comp ht⟩
  obtain ⟨d,φ,_,hl'',hd⟩ := cost_subsequence hl'
  have hf : d = squareCost := ContinuousMap.ext (Parabola.constants hρ hl'' h hV hd hj).2
  subst d
  obtain ⟨i,hi⟩ := (hd.eventually (eventually_mem_set.mpr hS)).exists
  exact hs (φ i) hi

def Canonical (A₀ W₀ : Curve) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ τ : Time,
    c*τ.val^(1/3:ℝ) ≤ A₀ τ ∧ A₀ τ ≤ C*τ.val^(1/3:ℝ) ∧
    c*τ.val^(2/3:ℝ) ≤ W₀ τ ∧ W₀ τ ≤ C*τ.val^(2/3:ℝ)

private theorem cube_root (ha : 0 < a) (hb : 0 < b) :
    (a^3)^(1/3:ℝ) = a ∧ (a^2/b)^(1/3:ℝ) = (b^(1/3:ℝ))⁻¹*a^(2/3:ℝ) := by
  rw [div_rpow (by positivity) hb.le,← rpow_natCast_mul ha.le,← rpow_natCast_mul ha.le]
  norm_num
  rw [div_eq_inv_mul]
  ring

theorem canonical (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν)
    (h : Brownian.Law σ V) (hV : 0 < V)
    (he : ∀ τ : Time, A₀ τ * τ.val = (W₀ τ)^2) : Canonical A₀ W₀ := by
  obtain ⟨c,C,hc,hC,hr⟩ := Parabola.ratios hρ hl h hV he
  refine ⟨min ((C^2)^(1/3:ℝ))⁻¹ (C^(1/3:ℝ))⁻¹,
    max ((c^2)^(1/3:ℝ))⁻¹ (c^(1/3:ℝ))⁻¹,by positivity,by positivity,fun τ => ?_⟩
  have ht : 0 < τ.val := τ.property
  have ha := hl.height_pos τ
  have hw := hl.width_pos τ
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hr τ
  have hx : (0:ℝ) ≤ 1/3 := by norm_num
  have hi := rpow_le_rpow (by positivity) h₁ hx
  have hj := rpow_le_rpow (by positivity) h₂ hx
  have hk := rpow_le_rpow (by positivity) h₃ hx
  have hl' := rpow_le_rpow (by positivity) h₄ hx
  rw [(cube_root ha hc).1,div_rpow ht.le (by positivity),div_eq_inv_mul] at hi hj
  rw [(cube_root hw hc).1,(cube_root ht hC).2] at hk
  rw [(cube_root hw hc).1,(cube_root ht hc).2] at hl'
  exact ⟨le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) hi,
    hj.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
    le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)) hk,
    hl'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩

/-- Quadratic current and deterministic cost, with two-sided scale bounds.
The cost converges along the same sequence as the profile and kernel. -/
theorem parabola (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν)
    (h : Brownian.Law σ V) (hV : 0 < V) (hj : LinearCurrent σ ν j) :
    (∀ p : ℝ, j p = p^2/4) ∧ CostLimit κ squareCost ∧
    (∀ τ : Time, A₀ τ * τ.val = (W₀ τ)^2) ∧ Canonical A₀ W₀ := by
  have hd := cost_quadratic hρ hl h hV hj
  have he := Parabola.identity hl hd squareCost_apply
  exact ⟨(Parabola.constants hρ hl h hV hd hj).1,hd,he,canonical hρ hl h hV he⟩

end
end KPZ.Drift
