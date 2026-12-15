module

public import KPZ.Barrier.Open
public import KPZ.Response.TailMoments

@[expose] public section

namespace KPZ.Barrier

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Response

theorem norm_capped {p : ℝ≥0∞} {d C : ℝ} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hd : 0 < d) (hC : 10 ≤ C) :
    ∃ (K : ℝ) (M : ℕ), 0 < K ∧ ∀ {Ω : Type} [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) (f : Ω → ℝ) (r : ℝ),
      1 ≤ r → Measurable f → (∀ ω, |f ω| ≤ speed*n) →
      (∀ u : ℝ, 1 ≤ u → μ.real {ω | C*u*r < |f ω|} ≤
        exp (-d*u) + 3/(n:ℝ)^M) →
      NormBound μ f p (K*r) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max 0 p.toReal)
  have hm₀ : 0 < m := by exact_mod_cast (le_max_left _ _).trans_lt hm
  have hm' : 1*p.toReal ≤ m := by rw [one_mul]; exact (le_max_right _ _).trans hm.le
  let A := (Nat.factorial (m+2):ℝ)/d^(m+2)
  have hA : 0 < A := by unfold A;positivity
  have hS := shellSum_pos
  have hC' : 0 < C := by linarith
  refine ⟨(1+2^m*(A+3)*shellSum)^p.toReal⁻¹*C,m+2,by positivity,?_⟩
  intro Ω _ μ _ n f r hr hf hb ht
  have hr' := zero_lt_one.trans_le hr
  rw [mul_assoc]
  apply norm_of_tail hp hp' hm₀ hm' (mul_pos hC' hr') (by positivity : 0 < A+3) hf
  intro u hu
  have hu' := zero_lt_one.trans_le hu
  rw [rpow_one,← mul_assoc,mul_comm u]
  rcases le_or_gt u n with hn|hn
  · apply (ht u hu).trans
    rw [add_div]
    apply add_le_add _ (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ hu'.le hn _))
    have h₁ := (div_le_iff₀ (by positivity : 0 < (Nat.factorial (m+2):ℝ))).mp
      (pow_div_factorial_le_exp (d*u) (by positivity) (m+2))
    unfold A
    rw [neg_mul,exp_neg,inv_eq_one_div,div_div,div_le_div_iff₀
      (exp_pos _) (by positivity)]
    simpa [mul_pow,mul_comm] using h₁
  have hn' : speed*n ≤ C*u*r := by
    exact (mul_le_mul (speed_ten.trans hC) hn.le (by positivity) hC'.le).trans
      (le_mul_of_one_le_right (by positivity) hr)
  have he : {ω | C*u*r < |f ω|} = ∅ :=
    Set.eq_empty_of_forall_notMem fun ω hh => hh.not_ge ((hb ω).trans hn')
  rw [he,measureReal_empty]
  positivity

theorem signed_barrier (h : 0 < loss (1/4)) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ a : ℝ, 0 < a → ∀ᶠ n : ℕ in atTop, ∀ r : ℝ, (n:ℝ)^a ≤ r →
      ∀ (S : Box) (U : Set ℤ), S.Nonempty → S ⊆ band 0 ((n:ℝ)^2) →
      (grid 1 n).real {ω | ¬Passage ω S U r} ≤ q →
      NormBound (grid 1 n) (cost S U) p (K*r) := by
  obtain ⟨C,hC,ht⟩ := passage_exponential h
  obtain ⟨K,M,hK,hn⟩ := norm_capped hp hp' (by linarith : 0 < (1-q)/8) hC
  refine ⟨K,hK,?_⟩
  intro a ha
  filter_upwards [ht q hq hq' a ha M,eventually_ge_atTop 1] with n ht hn' r hr S U hS hs hf
  have hr' := (one_le_rpow (show 1 ≤ (n:ℝ) by exact_mod_cast hn') ha.le).trans hr
  apply hn (grid 1 n) n _ _ hr' (cost_measurable S U) _ (ht r hr S U hS hs hf)
  intro ω
  rw [abs_of_nonneg (show 0 ≤ cost S U ω from capped_nonneg _ _)]
  exact capped_upper _ _

theorem signed_barrier_strip (h : 0 < loss (1/4)) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ a : ℝ, 0 < a → ∀ᶠ n : ℕ in atTop, ∀ r : ℝ, (n:ℝ)^a ≤ r →
      ∀ (D S : Box) (U : Set ℤ) (l v : ℤ), D = Finset.Icc l v →
      (l:ℝ)+r ≤ v → D.card ≤ n^4 → S.Nonempty → S ⊆ D →
      (grid 1 n).real {ω | ¬Crossing D ω S U r} ≤ q →
      NormBound (grid 1 n) (stripCost D S U) p (K*r) := by
  obtain ⟨C,hC,ht⟩ := strip_exponential h
  obtain ⟨K,M,hK,hn⟩ := norm_capped hp hp' (by linarith : 0 < (1-q)/4) hC
  refine ⟨K,hK,?_⟩
  intro a ha
  filter_upwards [ht q hq hq' a ha M,eventually_ge_atTop 1] with
    n ht hn' r hr D S U l v hz hw hD hS hs hf
  have hr' := (one_le_rpow (show 1 ≤ (n:ℝ) by exact_mod_cast hn') ha.le).trans hr
  apply hn (grid 1 n) n _ _ hr' (stripCost_measurable D S U)
  · intro ω
    rw [abs_of_nonneg (show 0 ≤ stripCost D S U ω from capped_nonneg _ _)]
    exact capped_upper _ _
  intro u hu
  apply le_trans _ (ht r hr D S U l v hz hw hD hS hs hf u hu)
  exact measureReal_mono (fun _ h' => strip_cost_tail h') (measure_ne_top _ _)

end
end KPZ.Barrier
