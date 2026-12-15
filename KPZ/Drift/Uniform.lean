module

public import KPZ.Drift.Support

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

variable {s : Time}

def Uniform (A₀ : Curve) (d : Line) (η ε C q : ℝ) (s τ : Time) (u : ℝ) (w : Pair) :=
  Stable τ w ∧ ∀ z : ℝ,
    |payoff τ w (τ.val*z)+τ.val*d z| ≤
      ε*(τ.val*d z) + C*A₀ s*u^q*(max 1 |z|)^(1+η)

theorem uniform_tail (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν)
    (hd : CostLimit κ d) (hη : 0 < η) (hε : 0 < ε) :
    ∃ C q : ℝ, 0 < C ∧ 0 < q ∧
      ∀ s τ : Time, unitTime ≤ s → τ.val = W₀ s → ∀ u : ℝ, 1 ≤ u →
        Except (σ.prod ν : Measure Pair) (C*exp (-u)) (Uniform A₀ d η ε C q s τ u) := by
  obtain ⟨M,p,L,hM,hp,hL,hprofile⟩ := growth hρ hl hη
  obtain ⟨D,q,hD,hq,hshape⟩ := cont_shape hε
  have hD' := zero_lt_one.trans_le hD
  have hq' := zero_lt_one.trans_le hq
  let E := D*2^q
  let C := max (L+D) (M+E)
  have he : 0 < E := by unfold E;positivity
  have hC : 0 < C := lt_of_lt_of_le (add_pos hL hD') (le_max_left _ _)
  refine ⟨C,max p q,hC,lt_max_of_lt_left hp,fun s τ hs ht u hu => ?_⟩
  have h₁ := (hprofile s 0 u hu).pull (measurePreserving_fst (ν := (ν : Measure Intrinsic.Passage)))
  have h₂ := (hshape hl hd τ 0 u hu).pull (measurePreserving_snd (μ := (σ : Measure Line)))
  have hm := stable hρ hl τ
  rw [ProbabilityMeasure.toMeasure_prod] at hm ⊢
  apply ((h₁.and h₂).mono (by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)).eventually
  filter_upwards [hm] with w hw h
  refine ⟨hw,fun z => ?_⟩
  have ht' : 0 < τ.val := τ.property
  have ha := hl.height_pos s
  have hv := hl.height_pos τ
  have hu' := zero_lt_one.trans_le hu
  let r := max 1 |z|
  have hr : 1 ≤ r := le_max_left _ _
  have hr' : 1 ≤ r^(1+η) := one_le_rpow hr (by positivity)
  have hf := h.1 (τ.val*z) 0 (by simpa using (hl.width_pos s).le)
  rw [radius,sub_zero,abs_mul,abs_of_pos ht',← ht,mul_div_cancel_left₀ _ ht'.ne'] at hf
  have hg := h.2 (τ.val*z) 0 0 (.inr rfl)
  rw [zero_sub,neg_div,mul_div_cancel_left₀ _ ht'.ne',hd.even,sub_self,abs_zero,
    zero_div,add_zero] at hg
  have hu₁ : 0 ≤ u+log 2 := add_nonneg hu'.le (log_nonneg one_le_two)
  have hu₂ : u+log 2 ≤ 2*u := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hh : D*(u+log 2)^q*A₀ τ ≤ E*A₀ s*u^(max p q)*r^(1+η) := by
    have he' := le_mul_of_one_le_right (by positivity : 0 ≤ E*A₀ s*u^(max p q)) hr'
    apply le_trans _ he'
    have hh := mul_le_mul (mul_le_mul_of_nonneg_left (rpow_le_rpow hu₁ hu₂ hq'.le)
      hD'.le) (width_time hl hs ht).1 hv.le (by positivity)
    rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) hu'.le] at hh
    apply hh.trans
    unfold E
    exact le_trans (le_of_eq (by ring :
      D*(2^q*u^q)*A₀ s = D*2^q*A₀ s*u^q)) (mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_exponent_le hu (le_max_right _ _)) (by positivity))
  have hh' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hu (le_max_left p q))
      hM.le) (zero_le_one.trans hr')) ha.le
  rw [payoff,offer,add_sub_right_comm,add_assoc]
  apply (abs_add_le _ _).trans
  apply le_trans (add_le_add hf hg)
  have hC₀ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right (L+D) (M+E)) ha.le)
      (show 0 ≤ u^(max p q) by positivity)) (zero_le_one.trans hr')
  change _ ≤ _ + max (L+D) (M+E)*A₀ s*u^(max p q)*r^(1+η)
  unfold r at *
  linarith only [hC₀,hh,hh']

end Parabola

end
end KPZ.Drift
