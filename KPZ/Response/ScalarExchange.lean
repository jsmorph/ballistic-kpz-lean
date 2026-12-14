module

public import KPZ.Response.Experiment

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

/-- The scalar estimate (plex-exchange) with the integrals evaluated as
the change in the second moment and the probability of a common endpoint. -/
def ExchangeAt (N : ℝ≥0) (R : ℕ) (g ε : ℝ) : Prop :=
  ∀ e f : Experiment, e.Admissible R g → f.Admissible R g →
    |e.response N * f.merger N - e.merger N * f.response N| ≤ ε

variable {N : ℝ≥0} {R m : ℕ} {g ε q B : ℝ}

private theorem weighted_response {X Y : ℕ → ℝ} {a b : ℝ}
    (h : ∀ i ∈ Finset.range m, |a*Y i - b*X i| ≤ ε) :
    |a*(∑ i ∈ Finset.range m, Y i) - b*(∑ i ∈ Finset.range m, X i)| ≤ m*ε := by
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (by simpa using Finset.sum_le_sum h)

private theorem average_error {x y a b S T : ℝ} (hm : 0 < m) (hq : 0 ≤ q)
    (hS : |S| ≤ m*B) (hT : (m:ℝ)/2 ≤ T)
    (h₁ : |x*T - a*S| ≤ m*ε) (h₂ : |y*T - b*S| ≤ m*ε)
    (h₃ : |a-b| ≤ q) : |x-y| ≤ 4*ε + 2*q*B := by
  have h₄ : |(a-b)*S| ≤ q*(m*B) := by rw [abs_mul]; gcongr
  have h₅ : |(x-y)*T| ≤ 2*(m*ε) + q*(m*B) := by
    rw [show (x-y)*T = (x*T-a*S)-(y*T-b*S)+(a-b)*S by ring]
    apply (abs_add_le _ _).trans
    exact add_le_add ((abs_sub _ _).trans ((add_le_add h₁ h₂).trans_eq (two_mul _).symm)) h₄
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  rw [abs_mul,abs_of_nonneg ((by positivity : 0 ≤ (m:ℝ)/2).trans hT)] at h₅
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (m:ℝ)/2)
  exact ((mul_le_mul_of_nonneg_left hT (abs_nonneg _)).trans h₅).trans_eq (by ring)

private theorem reference_sum (N : ℝ≥0) (m : ℕ) :
    (∑ i ∈ Finset.range m, (Experiment.pair 0 (m+i)).response N) =
      (flatSecond N (flatLevel 0) (m+m) - flatSecond N (flatLevel 0) m) / 2 := by
  simp only [Experiment.response_eq,Experiment.pair_left,flatStep,← Finset.sum_div]
  have he := Finset.sum_range_sub (fun i : ℕ => flatSecond N (flatLevel 0) (m+i)) m
  simp only [Nat.cast_zero,add_zero,Nat.cast_add,Nat.cast_one,← add_assoc] at he
  exact congrArg (· / 2) he

private theorem reference_admissible (hg : g ≤ m) (hr : 2*m ≤ R) {i : ℕ}
    (hi : i ∈ Finset.range m) : (Experiment.pair 0 (m+i)).Admissible R g := by
  rw [Finset.mem_range] at hi
  apply Experiment.pair_admissible
  · rw [mem_window]
    omega
  · simp [mem_window]
  · push_cast
    linarith [Nat.cast_nonneg (α := ℝ) i]

theorem ExchangeAt.step (h : ExchangeAt N R g ε)
    (hm : 0 < m) (hg : g ≤ m) (hr : 2*m ≤ R)
    (hq : q ≤ 1/2) (hc : (clocks N).real {ω | ¬CommonEnd R ω} ≤ q)
    (hB : |flatSecond N (flatLevel 0) (m+m) - flatSecond N (flatLevel 0) m| ≤ 2*m*B) :
    StepVariation N R g (4*ε + 2*q*B) := by
  let u := fun i : ℕ => Experiment.pair 0 (m+i)
  let X := fun i => (u i).response N
  let Y := fun i => (u i).merger N
  have hu (i) (hi : i ∈ Finset.range m) := reference_admissible hg hr hi
  have h₁ : |∑ i ∈ Finset.range m, X i| ≤ m*B := by
    unfold X u
    rw [reference_sum,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith
  have h₂ : (m:ℝ)/2 ≤ ∑ i ∈ Finset.range m, Y i := by
    have hh (i) (hi : i ∈ Finset.range m) : 1/2 ≤ Y i :=
      le_trans (by linarith : 1/2 ≤ 1-q) (Experiment.merger_lower (hu i hi) hc)
    simpa [div_eq_mul_inv] using Finset.sum_le_sum hh
  have havg (e : Experiment) (he : e.Admissible R g) :
      |e.response N*(∑ i ∈ Finset.range m, Y i) -
        e.merger N*(∑ i ∈ Finset.range m, X i)| ≤ m*ε :=
    weighted_response (fun i hi => h e (u i) he (hu i hi))
  intro s hs I hI z hz f j hj hgj
  let e : Experiment := ⟨I,hI,z,f,s⟩
  let e' := Experiment.pair j s
  have he : e.Admissible R g := ⟨hs,hz⟩
  have he' : e'.Admissible R g := Experiment.pair_admissible hs hj hgj
  have h₃ : |e.merger N - e'.merger N| ≤ q := by
    have h₄ := Experiment.merger_lower he hc
    have h₅ := Experiment.merger_lower he' hc
    exact abs_le.mpr ⟨by linarith [e'.merger_one N],by linarith [e.merger_one N]⟩
  have hh := average_error hm (measureReal_nonneg.trans hc) h₁ h₂ (havg e he) (havg e' he') h₃
  rw [Experiment.response_eq,Experiment.response_eq,← sub_div,abs_div,abs_of_pos
    (by norm_num : (0:ℝ) < 2)] at hh
  rw [show e'.left = flatLevel j from Experiment.pair_left j s] at hh
  exact ((div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mp hh).trans_eq (mul_comm _ _)

theorem ExchangeAt.shrink {S : ℕ} {g' : ℝ}
    (h : ExchangeAt N R g ε) (hr : S ≤ R) (hg : g ≤ g') :
    ExchangeAt N S g' ε := by
  have hh {i : ℤ} (hi : i ∈ window 0 S) := mem_window.mpr ((mem_window.mp hi).trans hr)
  have he {e : Experiment} (h₀ : e.Admissible S g') : e.Admissible R g :=
    ⟨hh h₀.1,fun i hi => ⟨hh (h₀.2 i hi).1,hg.trans (h₀.2 i hi).2⟩⟩
  exact fun _ _ ha hb => h _ _ (he ha) (he hb)

def ScalarExchange (ζ : ℝ) : Prop :=
  ∃ a c C : ℝ, 0 < a ∧ 0 < c ∧ 0 < C ∧ ∀ᶠ t : ℝ≥0 in atTop,
    ExchangeAt (t^(1+ζ)) ⌊(t:ℝ)^a * spatialWidth t⌋₊
      ((t:ℝ)^(-a)*spatialWidth t) (C*(t:ℝ)^(-c))

def CommonEndpoints (ζ : ℝ) : Prop :=
  ∃ a d D : ℝ, 0 < a ∧ 0 < d ∧ 0 < D ∧ ∀ᶠ t : ℝ≥0 in atTop,
    (clocks (t^(1+ζ))).real {ω | ¬CommonEnd ⌊(t:ℝ)^a*spatialWidth t⌋₊ ω} ≤
      D*(t:ℝ)^(-d)

end Response

end
end KPZ
