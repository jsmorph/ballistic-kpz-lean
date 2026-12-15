module

public import KPZ.Drift.Competitors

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

structure Options (τ : Time) (a b K : ℝ) (w : Pair) : Prop where
  center : gain τ 0 0 w ≤ K*a
  sides : ∀ x : ℝ, |x| = b → -K*a ≤ payoff τ w x
  difference : |gap (-b) b w.1| ≤ K*a

private theorem options_at (hl : Converges ρ κ A₀ W₀ σ ν) (hd : CostLimit κ d)
    (hu : 1 ≤ u) (hh : Bound A₀ W₀ C p τ u w 0)
    (hM : 0 < M) (hD : 0 < D) (hC : 0 < C) (k l : ℝ)
    (h₁ : ∀ x : ℝ, |w.1 x-w.1 0| ≤ M*u^k*(radius (W₀ τ) x 0)^(1+η)*A₀ τ)
    (h₂ : ∀ x : ℝ,
      |fieldAt w.2 0 τ.val τ.property x 0 + τ.val*d ((0-x)/τ.val)| ≤
        (1/2)*(τ.val*d ((0-x)/τ.val)) + D*u^l*A₀ τ) :
    Options τ (A₀ τ) (W₀ τ) (2+C*u^p+2*M*u^k+D*u^l) w := by
  have ha := hl.height_pos τ
  have hw := hl.width_pos τ
  have hu' := zero_lt_one.trans_le hu
  have ht : 0 < τ.val := τ.property
  have h₃ (x : ℝ) (hx : |x| = W₀ τ) : |w.1 x-w.1 0| ≤ M*u^k*A₀ τ := by
    simpa only [radius,sub_zero,hx,div_self hw.ne',max_self,one_rpow,mul_one] using h₁ x
  have h₄ := show 0 < C*u^p*A₀ τ by positivity
  have h₅ := show 0 < M*u^k*A₀ τ by positivity
  have h₆ := show 0 < D*u^l*A₀ τ by positivity
  constructor
  · have he : addDrift 0 w = w := by simp [addDrift]
    rw [gain,he,ContinuousMap.zero_apply,add_zero]
    linarith only [(abs_le.mp hh.change).2,h₅,h₆,ha]
  · intro x hx
    have hx' : τ.val*d ((0-x)/τ.val) = A₀ τ := by
      rw [zero_sub,← hd.radial,abs_div,abs_neg,hx,abs_of_pos ht,hd.units hl]
    have hf := (abs_le.mp (h₂ x)).1
    rw [hx'] at hf
    rw [payoff,offer]
    linarith only [hf,(abs_le.mp (h₃ _ hx)).1,h₄,h₅,ha]
  · have hp := h₃ (W₀ τ) (abs_of_pos hw)
    have hn := h₃ (-(W₀ τ)) ((abs_neg _).trans (abs_of_pos hw))
    rw [gap]
    have hi := abs_sub_le (w.1 (W₀ τ)) (w.1 0) (w.1 (-(W₀ τ)))
    rw [abs_sub_comm (w.1 0)] at hi
    linarith only [hi,hp,hn,h₄,h₆,ha]

theorem options (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ τ : Time, ∃ G : Set Pair, MeasurableSet G ∧
      1/2 ≤ (σ.prod ν : Measure Pair).real G ∧
      ∀ w ∈ G, Options τ (A₀ τ) (W₀ τ) K w := by
  obtain ⟨d,φ,_,hl',hd⟩ := cost_subsequence hl
  obtain ⟨c,η,hc,hη,hcost⟩ := deterministic hl' hd
  obtain ⟨D,q,hD,hq,hshape⟩ := cont_shape (half_pos zero_lt_one)
  obtain ⟨M,p,L,hM,hp,hL,hprofile⟩ := growth hρ hl hη
  have hD' := zero_lt_one.trans_le hD
  have hq' := zero_lt_one.trans_le hq
  let Y := D*3^q
  have hY : 0 < Y := by unfold Y;positivity
  obtain ⟨C,P,hC,_,h⟩ := bounds (half_pos hc) (show 0 < M+2*Y by positivity)
    (lt_max_of_lt_left hp : 0 < max p q) hη
  have ht := tendsto_exp_neg_atTop_nhds_zero.const_mul (L+D)
  rw [mul_zero] at ht
  obtain ⟨u,hu,hu'⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (ht.eventually_le_const (half_pos zero_lt_one))).exists
  have hu₀ := zero_lt_one.trans_le hu
  have hC' := zero_lt_one.trans_le hC
  let K := 2+C*u^P+2*M*u^p+Y*u^q
  have hK : 1 ≤ K := by
    unfold K
    linarith only [show 0 < C*u^P by positivity,show 0 < 2*M*u^p by positivity,
      show 0 < Y*u^q by positivity]
  refine ⟨K,hK,fun τ => ?_⟩
  have ha := hl.height_pos τ
  have hw := hl.width_pos τ
  have hy : |(0:ℝ)-0| ≤ W₀ τ := by simpa using hw.le
  have h₁ := (hprofile τ 0 u hu).pull (measurePreserving_fst (ν := (ν : Measure Intrinsic.Passage)))
  have h₂ := (hshape hl' hd τ 0 u hu).pull (measurePreserving_snd (μ := (σ : Measure Line)))
  have he : Except (σ.prod ν : Measure Pair) (1/2) (Options τ (A₀ τ) (W₀ τ) K) := by
    have hs := Profiles.optimized hρ hl
    rw [ProbabilityMeasure.toMeasure_prod] at hs ⊢
    apply ((h₁.and h₂).mono (by rw [← add_mul];exact hu')).eventually
    filter_upwards [hs] with w hs hw'
    have h₃ := fun x => hw'.1 x 0 hy
    have h₄ := envelope (w := w) hD' hq' hu hw ha hw'.2 hy
    have hb := h ha hw hu (hs τ).1 (control hd.zero hd.nonneg hM hY hη hu ha (fun x => hcost τ x 0) h₃ h₄)
    exact options_at hl' hd hu hb hM hY hC' p q h₃ h₄
  let S := {w | ¬Options τ (A₀ τ) (W₀ τ) K w}
  refine ⟨(toMeasurable (σ.prod ν : Measure Pair) S)ᶜ,(measurableSet_toMeasurable _ _).compl,?_,
    fun _ hw => by_contra fun hn => hw (subset_toMeasurable _ _ hn)⟩
  rw [probReal_compl_eq_one_sub (measurableSet_toMeasurable _ _),measureReal_def,measure_toMeasurable]
  change ((σ.prod ν : Measure Pair) S).toReal ≤ 1/2 at he
  linarith

end Parabola

end
end KPZ.Drift
