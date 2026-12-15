module

public import KPZ.Drift.Dyadic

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

theorem absorb (hc : 0 < c) (hK : 0 < K) (hp : 0 < p) (hη : 0 < η) :
    ∃ C q : ℝ, 1 ≤ C ∧ K ≤ C ∧ 1 ≤ q ∧ p ≤ q ∧
      ∀ u r : ℝ, 1 ≤ u → 1 ≤ r →
        (1 < r → c*r^(1+2*η) ≤ K*u^p*r^(1+η)) →
        r ≤ C*u^q ∧ K*u^p*r^(1+η) ≤ C*u^q := by
  let D := (K/c)^(η⁻¹)
  let M := max 1 D
  let a := p*η⁻¹
  have hM : 1 ≤ M := le_max_left _ _
  have hM' := zero_lt_one.trans_le hM
  have ha : 0 < a := by unfold a;positivity
  let q := 1+p+a*(1+η)
  have hq : 1 ≤ q := by unfold q;linarith [show 0 < a*(1+η) by positivity]
  have hq' : p ≤ q := by unfold q;linarith [show 0 < a*(1+η) by positivity]
  let C := max (max M K) (K*M^(1+η))
  have hm : M ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hk : K ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨C,q,hM.trans hm,hk,hq,hq',fun u r hu hr h => ?_⟩
  have hu' := zero_lt_one.trans_le hu
  have hr' := zero_lt_one.trans_le hr
  have h₁ : r ≤ M*u^a := by
    rcases hr.eq_or_lt with h₁|h₁
    · exact h₁.ge.trans (one_le_mul_of_one_le_of_one_le hM (one_le_rpow hu ha.le))
    have h₂ := h h₁
    rw [show 1+2*η = η+(1+η) by ring,rpow_add hr',← mul_assoc c,
      mul_le_mul_iff_left₀ (by positivity : 0 < r^(1+η))] at h₂
    have h₃ : r^η ≤ K/c*u^p := by
      rw [div_mul_eq_mul_div,le_div_iff₀' hc]
      exact h₂
    have hv := rpow_le_rpow (by positivity) h₃ (inv_pos.mpr hη).le
    rw [← rpow_mul hr'.le,mul_inv_cancel₀ hη.ne',rpow_one,
      mul_rpow (by positivity) (by positivity),← rpow_mul hu'.le] at hv
    exact hv.trans (mul_le_mul_of_nonneg_right (le_max_right 1 D) (by positivity))
  constructor
  · exact h₁.trans (mul_le_mul hm (rpow_le_rpow_of_exponent_le hu
      (show a ≤ q by unfold q;nlinarith)) (by positivity) (hM'.le.trans hm))
  apply le_trans (mul_le_mul_of_nonneg_left (rpow_le_rpow hr'.le h₁
    (by positivity : 0 ≤ 1+η)) (by positivity))
  rw [mul_rpow hM'.le (by positivity),← rpow_mul hu'.le,
    show K*u^p*(M^(1+η)*u^(a*(1+η))) = K*M^(1+η)*(u^p*u^(a*(1+η))) by ring,
    ← rpow_add hu']
  exact mul_le_mul (le_max_right _ _) (rpow_le_rpow_of_exponent_le hu
    (show p+a*(1+η) ≤ q by unfold q;linarith)) (by positivity) (hK.le.trans hk)

def Control (A₀ W₀ : Curve) (K p c η : ℝ) (τ : Time) (u : ℝ) (w : Pair) (y : ℝ) :=
  |offer τ w y y - w.1 y| ≤ K*u^p*A₀ τ ∧
  ∀ x : ℝ, offer τ w y y ≤ offer τ w y x →
    let r := radius (W₀ τ) x y
    offer τ w y x - w.1 y ≤ K*u^p*r^(1+η)*A₀ τ ∧
    (1 < r → c*r^(1+2*η) ≤ K*u^p*r^(1+η))

theorem bounds (hc : 0 < c) (hK : 0 < K) (hp : 0 < p) (hη : 0 < η) :
    ∃ C q : ℝ, 1 ≤ C ∧ 1 ≤ q ∧ ∀ {A₀ W₀ : Curve} {τ : Time} {u : ℝ} {w : Pair} {y : ℝ},
      0 < A₀ τ → 0 < W₀ τ → 1 ≤ u → localized τ w →
      Control A₀ W₀ K p c η τ u w y → Bound A₀ W₀ C q τ u w y := by
  obtain ⟨C,q,hC,hKC,hq,hpq,h⟩ := absorb hc hK hp hη
  refine ⟨C,q,hC,hq,?_⟩
  intro A₀ W₀ τ u w y ha hw hu hl hb
  have hu' := zero_lt_one.trans_le hu
  have ht := hb.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul hKC
    (rpow_le_rpow_of_exponent_le hu hpq) (by positivity) (hK.le.trans hKC)) ha.le)
  refine ⟨hl,?_,?_,ht⟩
  · obtain ⟨x,hx⟩ := (hl.maximizes y).1
    have h₁ := (hl.maximizes y).2 (mem_range_self y)
    obtain ⟨h₂,h₃⟩ := hb.2 x (h₁.trans_eq hx.symm)
    refine abs_le.mpr ⟨(abs_le.mp ht).1.trans (sub_le_sub_right h₁ _),?_⟩
    rw [← hx]
    exact h₂.trans (mul_le_mul_of_nonneg_right
      (h u _ hu (radius_one _ _ _) h₃).2 ha.le)
  intro x hx
  exact (displacement hw x y).trans (mul_le_mul_of_nonneg_right
    (h u _ hu (radius_one _ _ _) (hb.2 x hx).2).1 hw.le)

end
end KPZ.Drift
