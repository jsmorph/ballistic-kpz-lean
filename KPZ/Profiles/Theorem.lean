module

public import KPZ.Profiles.Invariant
public import KPZ.Profiles.Current
public import KPZ.Profiles.Width

@[expose] public section

namespace KPZ.Profiles

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Equilibrium Fields Intervals Response
variable {ρ : ProbabilityMeasure Profile} {s t : ℝ≥0} {m n k : ℕ}
  {x y j : ℤ} {a b c₀ C A D R L p q η ε δ u v : ℝ}

open Interpolation Set
open KPZDirectedLandscape KPZDirectedLandscape.FieldProbability
variable {α d h l r u₁ u₂ : ℝ} {i : ℤ} {p₀ : ℝ≥0∞} {κ : ℕ → ℕ} {ν : FieldLaw}

open scoped Intrinsic
variable {σ : LineLaw} {A₀ W₀ : Curve} {τ : Time}

abbrev Exponent := {p : ℝ≥0∞ // 1 ≤ p ∧ p ≠ ∞}

structure Limit (A₀ W₀ : Curve) (σ : LineLaw) (ν : FieldLaw)
    (c : ℝ) (C : Exponent → ℝ) : Prop where
  field : Geodesics.Laws.Limit ν
  independent : ProbabilityTheory.IndepFun Prod.fst Prod.snd (σ.prod ν : Measure Pair)
  pinned : ∀ᵐ f ∂(σ : Measure Line), f 0 = 0
  sublinear : ∀ᵐ f ∂(σ : Measure Line), Sublinear f
  increments : ∀ u, MeasurePreserving (recenter u) (σ : Measure Line) σ
  centered : ∀ u, Integrable (fun f : Line => f u) (σ : Measure Line) ∧
    (∫ f, f u ∂(σ : Measure Line)) = 0
  variational : ∀ᵐ p₁ ∂(σ.prod ν : Measure Pair), ∀ τ : Time, ∀ y : ℝ,
    IsGreatest (range (offer τ p₁ y)) (evolve τ p₁ y) ∧
    IsGreatest (range (offer τ (flatten p₁) y)) (evolve τ (flatten p₁) y)
  invariant : ∀ τ, MeasurePreserving (update τ) (σ.prod ν : Measure Pair) σ
  stationary_mean : ∀ τ, Integrable (fun p₁ => evolve τ p₁ 0) (σ.prod ν : Measure Pair) ∧
    (∫ p₁, evolve τ p₁ 0 ∂(σ.prod ν : Measure Pair)) = 0
  flat_mean : ∀ τ, Integrable (fun p₁ => evolve τ (flatten p₁) 0) (σ.prod ν : Measure Pair) ∧
    (∫ p₁, evolve τ (flatten p₁) 0 ∂(σ.prod ν : Measure Pair)) ≤ -c*A₀ τ
  moments : ∀ τ : Time, ∀ p : Exponent,
    c*A₀ τ ≤ (∫ f, |f (W₀ τ)| ∂(σ : Measure Line)) ∧
    (∫ f, |f (W₀ τ)| ∂(σ : Measure Line)) ≤ lpNorm (maximum (W₀ τ)) p.val (σ : Measure Line) ∧
    NormBound (σ : Measure Line) (maximum (W₀ τ)) p.val (C p*A₀ τ)

theorem mean_le_sup (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν)
    (τ : Time) (hp : 1 ≤ p₀) (h : NormBound (σ : Measure Line) (maximum (W₀ τ)) p₀ C) :
    (∫ f, |f (W₀ τ)| ∂(σ : Measure Line)) ≤ lpNorm (maximum (W₀ τ)) p₀ (σ : Measure Line) := by
  have hi : NormBound (σ : Measure Line) (maximum (W₀ τ)) p₀
      (lpNorm (maximum (W₀ τ)) p₀ (σ : Measure Line)) := ⟨h.finite,le_rfl⟩
  refine (integral_mono (centered hρ hl _).1.abs (hi.finite.integrable hp)
    (fun f => le_maximum f (abs_of_pos (hl.width_pos τ)).le)).trans ?_
  exact (le_abs_self _).trans (hi.mean hp)

/-- Proposition 20.2 with the pressure normalization.  The constants are uniform
in the duration and in the convergent subsequence. -/
theorem continuous_profiles (hρ : StationarySlopes ρ) :
    ∃ (c : ℝ) (C : Exponent → ℝ), 0 < c ∧ (∀ p, 0 < C p) ∧
      ∀ {κ : ℕ → ℕ} {A₀ W₀ : Curve} {σ : LineLaw} {ν : FieldLaw},
      Converges ρ κ A₀ W₀ σ ν → Limit A₀ W₀ σ ν c C := by
  obtain ⟨c,hc,h⟩ := flat_current hρ beta_upper_growth
  obtain ⟨b,hb,hlow⟩ := lower_limit hρ beta_upper_growth
  choose C hC hU using fun p : Exponent => upper hρ p.property.1 p.property.2
  refine ⟨min c b,C,lt_min hc hb,hC,fun {κ A₀ W₀ σ ν} hl =>
    ⟨hl.field,ProbabilityTheory.indepFun_prod measurable_id measurable_id,pinned hρ hl,
      sublinear hρ hl,increments hρ hl,centered hρ hl,?_,invariant hρ hl,
      zero_current hρ hl,?_,?_⟩⟩
  · filter_upwards [optimized hρ hl] with p₁ hp τ y
    exact ⟨(hp τ).1.maximizes y,(hp τ).2.maximizes y⟩
  · intro τ
    exact ⟨(h hl τ).1,(h hl τ).2.trans (mul_le_mul_of_nonneg_right
      (neg_le_neg (min_le_left _ _)) (hl.height_pos τ).le)⟩
  · intro τ p
    have hu := hU p hl τ
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) (hl.height_pos τ).le).trans
      (hlow hl τ),mean_le_sup hρ hl τ p.property.1 hu,hu⟩

end
end KPZ.Profiles
