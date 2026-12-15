module

public import KPZ.Comparison.Endpoint.Step

@[expose] public section

namespace KPZ.Comparison.Endpoint

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals

variable {b : Bool} {M T t u : ℝ≥0} {x y z : ℤ} {ω η ξ : Slice}
  {A C D H P α c E F G a p q δ r : ℝ}
  {K S : ℝ≥0} {B θ : ℝ}

theorem contract_tail (hB : 0 < B) (hθ : 1 < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 ≤ r → B * exp (-r) + C * exp (-(θ*r)) ≤ C*exp (-r) := by
  have hh : 0 < 1-exp (1-θ) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  let C := B/(1-exp (1-θ))
  have hC := div_pos hB hh
  refine ⟨C,hC,?_⟩
  intro r hr
  have he : exp (-(θ*r)) ≤ exp (1-θ)*exp (-r) := by
    rw [← exp_add,exp_le_exp]
    linarith only [mul_nonneg (sub_nonneg.mpr hθ.le) (sub_nonneg.mpr hr)]
  have hc : C*(1-exp (1-θ)) = B := div_mul_cancel₀ _ hh.ne'
  linarith only [mul_le_mul_of_nonneg_left he hC.le,congrArg (· * exp (-r)) hc]

theorem iterate (hK : 1 < K) (hH : 0 < H)
    (hθ : 1 < θ) (hθ' : θ ≤ (K:ℝ)^δ) (hθ'' : θ^p ≤ 3/2)
    (hC : 0 < C) (hc : ∀ r : ℝ, 1 ≤ r → B * exp (-r) + C * exp (-(θ*r)) ≤ C*exp (-r))
    (h : ∀ t : ℝ≥0, S ≤ t → ∀ r : ℝ, 1 ≤ r → r ≤ (t:ℝ)^δ → CutStep K D H B p r t)
    (ht : 0 < t) (hs : S ≤ t) (hT : t ≤ T) (hr : 1 ≤ r) (hr' : r ≤ (t:ℝ)^δ)
    (hz : |(z:ℝ)| ≤ D*spatialWidth T) (b : Bool) (a : ℝ) :
    Except process (C*exp (-r)) (Confined b a T t z (H*r^p)) := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (T/t) hK
  rw [div_lt_iff₀ ht] at hn
  induction n generalizing t r with
  | zero => rw [pow_zero,one_mul] at hn; exact (hT.not_gt hn).elim
  | succ n ih =>
    have he : Except process (C*exp (-(θ*r))) (fun ρ =>
        K*t ≤ T → Confined b a T (K*t) z (H*(3/2)*r^p) ρ) := by
      by_cases hl : K*t ≤ T
      · have hk₀ := zero_lt_one.trans hK
        have hu := one_le_mul_of_one_le_of_one_le hθ.le hr
        have hu' : θ*r ≤ (↑(K*t) : ℝ)^δ := by
          rw [NNReal.coe_mul,mul_rpow K.coe_nonneg t.coe_nonneg]
          exact mul_le_mul hθ' hr' (zero_le_one.trans hr) (by positivity)
        rw [pow_succ,mul_assoc] at hn
        apply (ih (mul_pos hk₀ ht) (hs.trans (le_mul_of_one_le_left ht.le hK.le))
          hl hu hu' hn).imp
        intro ρ hρ _
        apply hρ.mono
        rw [mul_rpow (zero_le_one.trans hθ.le) (zero_le_one.trans hr),← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ'' hH.le)
          (rpow_nonneg (zero_le_one.trans hr) _)
      · exact (Except.of_ae (ae_of_all _ (fun _ e => (hl e).elim))).mono (by positivity)
    apply (((h t hs r hr hr' T hT z hz b a).and he).mono (hc _ hr)).imp
    exact fun _ h => h.1 h.2

theorem Hypotheses.confined_eventually (h : Hypotheses) (hD : 1 ≤ D) :
    ∃ C p δ : ℝ, 0 < C ∧ 0 < p ∧ 0 < δ ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ r : ℝ,
      1 ≤ r → r ≤ (t:ℝ)^δ → ∀ T ≥ t, ∀ z : ℤ, |(z:ℝ)| ≤ D*spatialWidth T →
        ∀ (b : Bool) (a : ℝ),
          Except process (C*exp (-r)) (Confined b a T t z (C*r^p)) := by
  obtain ⟨K,hK,H,B,p,δ,hH,hB,hp,hδ,h⟩ := h.cut_step hD
  obtain ⟨θ,hθ,hθ',hθ''⟩ := slow_factor hK hp hδ
  obtain ⟨C,hC,hc⟩ := contract_tail hB hθ
  obtain ⟨S,h⟩ := eventually_atTop.mp h
  refine ⟨max C H,p,δ,hC.trans_le (le_max_left _ _),hp,hδ,?_⟩
  filter_upwards [eventually_ge_atTop S,eventually_gt_atTop 0] with t hs ht r hr hr' T hT z hz b a
  apply ((iterate hK hH hθ hθ' hθ'' hC hc h ht hs hT hr hr' hz b a).mono
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)).imp
  exact fun _ hh => hh.mono (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (rpow_nonneg (zero_le_one.trans hr) _))

end
end KPZ.Comparison.Endpoint
