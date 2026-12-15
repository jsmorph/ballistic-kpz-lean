module

public import KPZ.Comparison.Shape.Error

@[expose] public section

namespace KPZ.Comparison.Shape

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals Endpoint

variable {q r z x y p v w b α ε η δ D M A H C R K L U E : ℝ} {t h T : ℝ≥0}
  {i j k : ℤ} {ω : Slice} {ρ : Timeline}
  {N l m : ℕ} {n : ℝ≥0} {a d e u : ℝ}
  {S : Set ℝ} {f g : ℝ} {o : ℤ}

def Joint (q ε C p : ℝ) (S : Set ℝ) (n : ℝ≥0) (r : ℝ) (ρ : Timeline) :=
  ∀ a ∈ S, ∀ d ∈ S, -(n:ℝ) ≤ a → a < d → d ≤ n →
    ∀ (i o : ℤ) (R : ℝ), weight n (spanScale a d) i r ≤ R →
      weight n (spanScale a d) o r ≤ R →
      Estimate q ε (duration a d) (C*R) (C*R^p*beta (spanScale a d)) i o (ρ (a,d))

theorem joint (h : Endpoint.Hypotheses) (hq : Cone q) (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ C p : ℝ, 1 ≤ C ∧ 1 ≤ p ∧ ∀ S : Set ℝ, S.Countable → ∀ n : ℝ≥0, 1 ≤ n →
      ∀ r : ℝ, 1 ≤ r → Except process (C*exp (-r)) (Joint q ε C p S n r) := by
  obtain ⟨v,η,M,hm⟩ := margins h.window hq he he'
  have hM := hm.scale
  have hb : 1 ≤ 2*M+2 := by linarith
  obtain ⟨C,p,hC,hp,h₀⟩ := on_grid h hm.larger hm.tol hm.small hb
  have hc := zero_lt_one.trans_le hC
  have hp' := zero_lt_one.trans_le hp
  obtain ⟨D,hD,h₁⟩ := waits (ε := η) h.growth hm.larger hb hc hp'
  let A := C+2*D+M
  let K := (2+priceFactor q)*A*(1+2*M)^p
  have hA : M ≤ A := by unfold A; linarith
  have hA' : C ≤ A := by unfold A; linarith
  have hK : C ≤ K := by
    have hA₀ := hc.trans_le hA'
    have hq' : 1 ≤ 2+priceFactor q := by linarith only [hq.price_one]
    exact hA'.trans ((le_mul_of_one_le_left hA₀.le hq').trans
      (le_mul_of_one_le_right (by have := hq.price_one; positivity)
        (one_le_rpow (by linarith) hp'.le)))
  refine ⟨K,p,hC.trans hK,hp,?_⟩
  intro S hS n hn r hr
  apply ((h₀ n hn r hr).mono (mul_le_mul_of_nonneg_right hK (exp_pos _).le)).eventually
  filter_upwards [coherent (grid_countable hS)] with ρ hh hg
  intro a ha d hd ha' had hd' i o R hi ho
  obtain ⟨l,j,k,hf⟩ := frame hn hM ha' hd' had
  have hR := (hr.trans (weight_ge (zero_lt_one.trans_le hn) _ _ _)).trans hi
  have hi' := h₁ hr hh hg hf.size hf.first hf.left_last i
  have ho' := h₁ hr hh hg hf.size hf.right_first hf.last o
  apply elevated_estimate (l := l) hq he hm hA hp hR had
  apply hf.between hM ha hd had hh hg hi' ho'
  · have hw := zero_lt_one.trans_le (hr.trans (weight_ge (zero_lt_one.trans_le hn) (tick l) i r))
    exact mul_le_mul hA' (hf.weight_le hM had hr hi) hw.le (hc.trans_le hA').le
  have h₂ := hf.error hM had hr hp'.le hi
  have h₃ := hf.error hM had hr hp'.le ho
  have h₄ := (zero_le_one.trans (error_one (zero_lt_one.trans_le hn) hr hp'.le _ _)).trans h₂
  unfold A
  linarith only [mul_le_mul_of_nonneg_left h₂ hc.le,mul_le_mul_of_nonneg_left h₂ hD.le,
    mul_le_mul_of_nonneg_left h₃ hD.le,mul_nonneg (by linarith : 0 ≤ M) h₄]

end
end KPZ.Comparison.Shape
