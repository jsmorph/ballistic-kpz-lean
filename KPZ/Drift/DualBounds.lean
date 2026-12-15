module

public import KPZ.Drift.Uniform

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

theorem lower (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν)
    (hd : CostLimit κ d) (hj : LinearCurrent σ ν j) (p z : ℝ) (hε : 0 < ε) :
    p*z-(1+ε)*d z ≤ j p := by
  obtain ⟨C,q,hC,_,h⟩ := uniform_tail hρ hl hd zero_lt_one hε
  let K := C*(max 1 |z|)^(1+(1:ℝ))
  have hK : C ≤ K := le_mul_of_one_le_right hC.le (one_le_rpow (le_max_left _ _)
    (by positivity))
  have hK' := hC.trans_le hK
  rw [← neg_le_neg_iff]
  apply expectation hl (X := fun τ w => -gain τ (linearDrift p) 0 w)
    (fun _ => (measurable_gain _ _ _).neg)
    (fun τ => ((linear_memLp hρ hl τ p).integrable (by norm_num)).neg)
    (fun τ => by rw [integral_neg,hj,mul_neg]) hK' q
  intro s τ hs ht u hu
  apply ((h s τ hs ht u hu).mono (mul_le_mul_of_nonneg_right hK (exp_pos _).le)).imp
  intro w hw
  have h₁ := (hw.1.linear_max p).2 (mem_range_self (τ.val*z))
  have h₂ := (abs_le.mp (hw.2 z)).1
  unfold K
  linarith only [h₁,h₂]

theorem fee (hl : Converges ρ κ A₀ W₀ σ ν) (hd : CostLimit κ d)
    (hc : 0 < c) (hη : 0 < η)
    (hf : ∀ z : ℝ, 1 < |z| → c*|z|^(1+2*η) ≤ d z)
    (hC : 0 < C) (hq : 0 < q) (hε : 0 < ε) :
    ∃ D P : ℝ, C ≤ D ∧ 1 ≤ P ∧
      ∀ s τ : Time, unitTime ≤ s → τ.val = W₀ s → ∀ u : ℝ, 1 ≤ u → ∀ z : ℝ,
        C*A₀ s*u^q*(max 1 |z|)^(1+η) ≤ ε*(τ.val*d z) + D*A₀ s*u^P := by
  obtain ⟨D,P,hD,hCD,hP,_,h⟩ := absorb (mul_pos hε hc) hC hq hη
  refine ⟨D,P,hCD,hP,fun s τ hs ht u hu z => ?_⟩
  have hd' := hd.nonneg z
  have ht' : 0 < τ.val := τ.property
  have ha := hl.height_pos s
  have hu' := zero_lt_one.trans_le hu
  have hD' := zero_lt_one.trans_le hD
  let r := max 1 |z|
  have hr : 1 ≤ r := le_max_left _ _
  have hr' := zero_lt_one.trans_le hr
  rcases le_total (C*A₀ s*u^q*r^(1+η)) (ε*(τ.val*d z)) with he|he
  · exact he.trans (le_add_of_nonneg_right (by positivity))
  have hh : 1 < r → ε*c*r^(1+2*η) ≤ C*u^q*r^(1+η) := by
    intro hr₁
    have h₁ : 1 < |z| := lt_of_not_ge fun hz => hr₁.not_ge (max_le le_rfl hz)
    have h₂ : c*r^(1+2*η) ≤ d z := by
      rw [show r = |z| from max_eq_right h₁.le]
      exact hf z h₁
    have h₃ := mul_le_mul_of_nonneg_left (mul_le_mul (width_time hl hs ht).2 h₂
      (by positivity) ht'.le) hε.le
    apply le_of_mul_le_mul_left _ ha
    linarith only [h₃,he]
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  have hm := mul_le_mul_of_nonneg_right (h u r hu hr hh).2 ha.le
  unfold r at hm
  linarith only [hm]

theorem upper (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν)
    (hd : CostLimit κ d) (hj : LinearCurrent σ ν j)
    (hM : ∀ z : ℝ, p*z-d z ≤ M) (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    j ((1-2*ε)*p) ≤ (1-2*ε)*M := by
  obtain ⟨c,e,hc,he,hf⟩ := hd.lower hl.large
  let η := e/2
  have hη := half_pos he
  have h₀ (z : ℝ) (hz : 1 < |z|) : c*|z|^(1+2*η) ≤ d z := by
    have hh := hf _ _ zero_lt_one hz.le
    rw [hd.unit hl.large,div_one,mul_one,hd.radial] at hh
    unfold η
    rw [mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)]
    exact hh
  obtain ⟨C,q,hC,hq,h⟩ := uniform_tail hρ hl hd hη hε
  obtain ⟨D,P,hD,_,hcharge⟩ := fee hl hd hc hη h₀ hC hq hε
  apply expectation hl (X := fun τ => gain τ (linearDrift ((1-2*ε)*p)) 0)
    (fun _ => measurable_gain _ _ _) (fun τ => (linear_memLp hρ hl τ _).integrable
      (by norm_num)) (fun τ => hj τ _) (hC.trans_le hD) P
  intro s τ hs ht u hu
  apply ((h s τ hs ht u hu).mono (mul_le_mul_of_nonneg_right hD (exp_pos _).le)).imp
  intro w hw
  obtain ⟨x,hx⟩ := (hw.1.linear_max ((1-2*ε)*p)).1
  have ht' : 0 < τ.val := τ.property
  let z := x/τ.val
  have h₁ := (abs_le.mp (hw.2 z)).2
  have he' : 0 ≤ 1-2*ε := by linarith
  have h₂ := mul_le_mul_of_nonneg_left (hM z) (mul_nonneg ht'.le he')
  have h₃ := hcharge s τ hs ht u hu z
  have h₄ : τ.val*z = x := mul_div_cancel₀ _ ht'.ne'
  rw [h₄] at h₁
  dsimp only at hx
  linarith only [hx,h₁,h₂,h₃,congrArg (fun t => (1-2*ε)*p*t) h₄]

end Parabola

end
end KPZ.Drift
