module

public import KPZ.Comparison.Shape.Charge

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

theorem spanScale_bounds (hn : 1 ≤ n) (ha : -(n:ℝ) ≤ a) (hd : d ≤ n) (h : a < d) :
    (duration a d:ℝ) ≤ spanScale a d ∧ (spanScale a d:ℝ) ≤ 2*n := by
  have hn' : 1 ≤ (n:ℝ) := NNReal.coe_one.symm.le.trans hn
  rw [spanScale,NNReal.coe_max,NNReal.coe_one,span h.le]
  exact ⟨le_max_right _ _,max_le (by linarith) (by linarith)⟩

def Master (q ε C p : ℝ) (S : Set ℝ) (n : ℝ≥0) (r : ℝ) (ρ : Timeline) :=
  ∀ {a d : ℝ}, a ∈ S → d ∈ S → -(n:ℝ) ≤ a → a < d → d ≤ n →
    ∀ i o : ℤ, ∀ R : ℝ, weight n (spanScale a d) i r ≤ R ∨ weight n (spanScale a d) o r ≤ R →
      Estimate q ε (duration a d) (C*R) (C*R^p*beta (spanScale a d)) i o (ρ (a,d))

theorem Master.left (h : Master q ε C p S n r ρ) (ha : a ∈ S) (hd : d ∈ S)
    (ha' : -(n:ℝ) ≤ a) (had : a < d) (hd' : d ≤ n) (i o : ℤ) :
    Estimate q ε (duration a d) (C*weight n (spanScale a d) i r)
      (C*errorScale n (spanScale a d) i r p) i o (ρ (a,d)) := by
  rw [errorScale,← mul_assoc C]
  exact h ha hd ha' had hd' i o _ (Or.inl le_rfl)

theorem Master.right (h : Master q ε C p S n r ρ) (ha : a ∈ S) (hd : d ∈ S)
    (ha' : -(n:ℝ) ≤ a) (had : a < d) (hd' : d ≤ n) (i o : ℤ) :
    Estimate q ε (duration a d) (C*weight n (spanScale a d) o r)
      (C*errorScale n (spanScale a d) o r p) i o (ρ (a,d)) := by
  rw [errorScale,← mul_assoc C]
  exact h ha hd ha' had hd' i o _ (Or.inr le_rfl)

theorem master (h : Endpoint.Hypotheses) (hq : Cone q) (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ C p : ℝ, 1 ≤ C ∧ 1 ≤ p ∧ ∀ S : Set ℝ, S.Countable → ∀ n : ℝ≥0, 1 ≤ n →
      ∀ r : ℝ, 1 ≤ r → Except process (C*exp (-r)) (Master q ε C p S n r) := by
  have hη : 0 < ε/2 := by positivity
  obtain ⟨C,p,hC,hp,hj⟩ := joint h hq hη (by linarith)
  have hc := zero_lt_one.trans_le hC
  have hp' := zero_lt_one.trans_le hp
  obtain ⟨D,hD,hd⟩ := max_cost h.window hq hc hp' hη
  obtain ⟨A,hA,hl⟩ := max_length h.window hq hc
  let K := C+D+A
  have h₀ : C ≤ K := by unfold K; linarith
  have h₁ : D ≤ K := by unfold K; linarith
  have h₂ : A ≤ K := by unfold K; linarith
  refine ⟨K,p,hC.trans h₀,hp,?_⟩
  intro S hS n hn r hr
  apply ((hj S hS n hn r hr).mono (mul_le_mul_of_nonneg_right h₀ (exp_pos _).le)).imp
  intro ρ hh a d ha hd' ha' had hd'' i o R hR
  let t := spanScale a d
  have ht := spanScale_one a d
  have h₃ := hh a ha d hd' ha' had hd'' i o _ (le_max_left _ _) (le_max_right _ _)
  obtain ⟨h₄,h₅⟩ := spanScale_bounds hn ha' hd'' had
  have ha₀ : 0 < (duration a d:ℝ) := NNReal.coe_pos.mpr (span_pos had)
  have hb := hd n t hn ht h₅ _ ha₀ h₄ i o r hr
  have hv := hl n t hn ht h₅ _ ha₀ h₄ i o r hr
  let U := min (weight n t i r) (weight n t o r)
  have hU : U ≤ R := min_le_iff.mpr hR
  have hn' := zero_lt_one.trans_le hn
  have hU' : 0 ≤ U := zero_le_one.trans (le_min (hr.trans (weight_ge hn' _ _ _))
    (hr.trans (weight_ge hn' _ _ _)))
  have h₆ : D*U^p*beta t ≤ K*R^p*beta t := by
    have := beta_pos t
    gcongr
  constructor
  · intro hr'
    change (1-ε)*_ ≤ _ + K*R^p*beta t
    linarith only [h₃.lower hr',hb,h₆]
  · intro hz
    change _ ≤ _ + K*R^p*beta t
    linarith only [h₃.upper hz,hb,h₆]
  · intro hz ht'
    exact h₃.truePath hz (hv hz ((mul_le_mul h₂ hU hU' (hc.trans_le h₀).le).trans ht'))

end
end KPZ.Comparison.Shape
