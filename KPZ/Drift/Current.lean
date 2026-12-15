module

public import KPZ.Drift.Cost
public import KPZ.Drift.Localization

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

theorem Bound.mono (h : Bound A₀ W₀ C p τ u w y) (hCD : C ≤ D)
    (hu : 1 ≤ u) (ha : 0 < A₀ τ) (hw : 0 < W₀ τ) :
    Bound A₀ W₀ D p τ u w y := by
  have hu' := zero_lt_one.trans_le hu
  have hc := mul_le_mul_of_nonneg_right hCD (by positivity : 0 ≤ u^p)
  exact ⟨h.stable,h.change.trans (mul_le_mul_of_nonneg_right hc ha.le),
    fun x hx => (h.distance x hx).trans (mul_le_mul_of_nonneg_right hc hw.le),
    h.vertical.trans (mul_le_mul_of_nonneg_right hc ha.le)⟩

theorem current_of (hwide : WideTail σ A₀ W₀)
    (hA : ∀ τ, 0 < A₀ τ) (hW : ∀ τ, 0 < W₀ τ)
    (hscale : ∀ {τ : Time} {T : ℝ≥0}, τ.val ≤ T → W₀ τ ≤ (T+1)*A₀ τ)
    (hs : ∀ᵐ w ∂(σ.prod ν : Measure Pair), ∀ (τ : Time) (g : Line) {A : ℝ≥0},
      LipschitzWith A g → localized τ (addDrift g w))
    (h₀ : d 0 = 0) (hd : ∀ x, 0 ≤ d x) (hc : 0 < c) (hη : 0 < η)
    (hcost : ∀ (τ : Time) (x y : ℝ), 1 < radius (W₀ τ) x y →
      c*(radius (W₀ τ) x y)^(1+2*η)*A₀ τ ≤ τ.val*d ((y-x)/τ.val))
    (hfield : ∃ D q : ℝ, 1 ≤ D ∧ 1 ≤ q ∧ ∀ (τ : Time) (z u : ℝ), 1 ≤ u →
      Except (ν : Measure Intrinsic.Passage) (D*exp (-u)) (ShapeAt A₀ W₀ d (1/2) D q τ z u))
    (A T : ℝ≥0) :
    ∃ C p : ℝ, 1 ≤ C ∧ 1 ≤ p ∧
      ∀ τ : Time, τ.val ≤ T → ∀ z u : ℝ, 1 ≤ u →
      Except (σ.prod ν : Measure Pair) (C*exp (-u)) (fun w =>
        ∀ g : Line, LipschitzWith A g → ∀ y : ℝ, |y-z| ≤ W₀ τ →
          Bound A₀ W₀ C p τ u (addDrift g w) y) := by
  obtain ⟨D,q,hD,hq,hshape⟩ := hfield
  obtain ⟨M,p,L,hM,hp,hL,hprofile⟩ := hwide.growth hA hW hη
  have hD' := zero_lt_one.trans_le hD
  have hq' := zero_lt_one.trans_le hq
  let X := M+A*(T+1)
  let Y := D*3^q
  have hX : 0 < X := by unfold X;positivity
  have hY : 0 < Y := by unfold Y;positivity
  obtain ⟨C,P,hC,hP,h⟩ := bounds (half_pos hc) (show 0 < X+2*Y by positivity)
    (lt_max_of_lt_left hp : 0 < max p q) hη
  refine ⟨max C (L+D),P,hC.trans (le_max_left _ _),hP,fun τ ht z u hu => ?_⟩
  have ha := hA τ
  have hw := hW τ
  have h₁ := (hprofile τ z u hu).pull (measurePreserving_fst (ν := (ν : Measure Intrinsic.Passage)))
  have h₂ := (hshape τ z u hu).pull (measurePreserving_snd (μ := (σ : Measure Line)))
  rw [ProbabilityMeasure.toMeasure_prod] at hs ⊢
  apply ((h₁.and h₂).mono (show _ ≤ max C (L+D)*exp (-u) by
    rw [← add_mul];exact mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le)).eventually
  filter_upwards [hs] with w he hw' g hg y hy
  apply Bound.mono _ (le_max_left _ _) hu ha hw
  apply h ha hw hu (he τ g hg)
  exact control h₀ hd hX hY hη hu ha (fun x => hcost τ x y)
    (fun x => drift (T := T) ha hw (hscale ht) hu hp hη hg (hw'.1 x y hy))
    (fun x => envelope (w := w) hD' hq' hu hw ha hw'.2 hy x)

/-- Simultaneous current and displacement bounds for all Lipschitz changes
of the stationary profile and all outputs in a prescribed window. -/
theorem current (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν) (A T : ℝ≥0) :
    ∃ C p : ℝ, 1 ≤ C ∧ 1 ≤ p ∧
      ∀ τ : Time, τ.val ≤ T → ∀ z u : ℝ, 1 ≤ u →
      Except (σ.prod ν : Measure Pair) (C*exp (-u)) (fun w =>
        ∀ g : Line, LipschitzWith A g → ∀ y : ℝ, |y-z| ≤ W₀ τ →
          Bound A₀ W₀ C p τ u (addDrift g w) y) := by
  obtain ⟨d,φ,_,hl',hd⟩ := cost_subsequence hl
  obtain ⟨c,η,hc,hη,hcost⟩ := deterministic hl' hd
  obtain ⟨D,q,hD,hq,hshape⟩ := cont_shape (half_pos zero_lt_one)
  exact current_of (wide_tail hρ hl) hl.height_pos hl.width_pos (fun ht => width_le hl ht)
    (optimized hρ hl) hd.zero hd.nonneg hc hη hcost ⟨D,q,hD,hq,hshape hl' hd⟩ A T

end
end KPZ.Drift
