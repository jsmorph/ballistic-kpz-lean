module

public import KPZ.Comparison.Motion.Enlarge

@[expose] public section

namespace KPZ.Comparison.Motion

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals Endpoint Shape

variable {q r z x y p v w b α ε η δ D M A H C R K L U E B P F G : ℝ} {t h T n s : ℝ≥0}
  {i j k o : ℤ} {ω : Slice} {ρ : Timeline} {S : Set ℝ} {a d e f g u : ℝ}
  {V : Set ℝ} {s₀ t₀ Δ : ℝ} {X Y : ℤ}

structure Region (q ε A C p H : ℝ) (S : Set ℝ) (n : ℝ≥0) (r : ℝ) (ρ : Timeline) : Prop where
  horizon : 1 ≤ n
  tail : 1 ≤ r
  constant : 1 ≤ C
  power : 1 ≤ p
  radius : 1 ≤ H
  coherent : Coherent S ρ
  localized : Localized S n A (H*r^p) ρ
  bound : ∀ {e f : ℝ} {j k : ℤ}, Slab S n e f → Near n (H*r^p) j ∨ Near n (H*r^p) k →
    Estimate q ε (duration e f) (C*bracket n (spanScale e f) r)
      (C*costScale n (spanScale e f) r p) j k (ρ (e,f))

theorem region (h : Endpoint.Hypotheses) (hq : Cone q) (hq' : 1/2 ≤ q)
    (he : 0 < ε) (he' : ε ≤ 1/2) (hA : 1 ≤ A) :
    ∃ C p H : ℝ, 1 ≤ C ∧ 1 ≤ p ∧ 1 ≤ H ∧ ∀ S : Set ℝ, S.Countable →
      ∀ n : ℝ≥0, 1 ≤ n → ∀ r : ℝ, 1 ≤ r →
        Except process (C*exp (-r)) (Region q ε A C p H S n r) := by
  obtain ⟨C,p,hC,hp,h₀⟩ := master h hq he (by linarith)
  have hc := zero_lt_one.trans_le hC
  have hp' := zero_lt_one.trans_le hp
  obtain ⟨H,hH,h₁⟩ := localizes h hq hq' he' hc hp' hA
  have hh := zero_lt_one.trans_le hH
  have hb : 1 ≤ 3+H+p := by linarith
  let D := C*(3+H+p)^p
  have hD : C ≤ D := le_mul_of_one_le_right hc.le (one_le_rpow hb hp'.le)
  have hD' : C*(3+H+p) ≤ D :=
    mul_le_mul_of_nonneg_left (by simpa using rpow_le_rpow_of_exponent_le hb hp) hc.le
  refine ⟨D,p,H,hC.trans hD,hp,hH,?_⟩
  intro S hS n hn r hr
  apply ((h₀ S hS n hn r hr).mono (mul_le_mul_of_nonneg_right hD (exp_pos _).le)).eventually
  filter_upwards [coherent hS] with ρ hs hm
  refine ⟨hn,hr,hC.trans hD,hp,hH,hs,h₁ hn hr hm,?_⟩
  intro e f j k h₂ h₃
  apply (regional h₂ (zero_lt_one.trans_le hn) hr hh.le hp'.le hm h₃).mono _ le_rfl
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hD' (zero_le_one.trans (hr.trans (bracket_ge _ _ _)))

structure Allowance (n t : ℝ≥0) (r Δ : ℝ) : Prop where
  total : Δ ≤ 2*beta n
  localCost : Δ ≤ r*beta t

theorem Allowance.of_le (hn : 1 ≤ n) (hr : 1 ≤ r) (hp : Problem S n A a d i o ρ)
    (hx : Portion S a d e f i o j k Δ ρ) (hΔ : Δ ≤ beta (spanScale e f)) :
    Allowance n (spanScale e f) r Δ :=
  ⟨hΔ.trans (beta_twice (zero_lt_one.trans_le hn) (spanScale_pos _ _)
      ((hx.slab hp).bound hn)),
    hΔ.trans (le_mul_of_one_le_left (beta_pos _).le hr)⟩

theorem Allowance.mono (h : Allowance n t r Δ) (hr : 1 ≤ r) (ht : 0 < t) (hs : t ≤ s) :
    Allowance n s r Δ :=
  ⟨h.total,h.localCost.trans (mul_le_mul_of_nonneg_left (beta_mono ht hs)
    (zero_le_one.trans hr))⟩

theorem Allowance.fee (h : Allowance n t r Δ) (hr : 1 ≤ r) (hp : 1 ≤ p) :
    Δ ≤ costScale n t r p := by
  have hg := bracket_ge n t r
  have hh : bracket n t r ≤ bracket n t r ^ p := by
    simpa using rpow_le_rpow_of_exponent_le (hr.trans hg) hp
  exact h.localCost.trans (mul_le_mul_of_nonneg_right (hg.trans hh) (beta_pos _).le)

theorem Region.larger (h : Region q ε A C p H S n r ρ) (ht : 1 ≤ t) (hs : Slab S n e f)
    (hi : Near n (H*r^p) j ∨ Near n (H*r^p) k)
    (h₁ : (t:ℝ) ≤ f-e) (h₂ : f-e ≤ K*t) :
    ∃ L, Estimate q ε (duration e f) L (C*K*costScale n t r p) j k (ρ (e,f)) := by
  have h₃ : t ≤ duration e f := by rwa [← NNReal.coe_le_coe,span hs.time.le]
  have h₄ : spanScale e f = duration e f := max_eq_right (ht.trans h₃)
  have h₅ := larger_cost ht h₃ (by rwa [span hs.time.le] : (duration e f:ℝ) ≤ K*t)
    (zero_lt_one.trans_le h.power) n h.tail
  refine ⟨_,(h.bound hs hi).mono le_rfl ?_⟩
  rw [h₄,mul_assoc C K]
  exact mul_le_mul_of_nonneg_left h₅ (zero_le_one.trans h.constant)

end
end KPZ.Comparison.Motion
