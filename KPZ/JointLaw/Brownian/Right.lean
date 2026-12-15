module

public import KPZ.JointLaw.Brownian.Adaptive

@[expose] public section

namespace KPZ.JointLaw.Branch

open MeasureTheory ProbabilityTheory Filter Real Set Topology
open scoped NNReal ENNReal
noncomputable section

open Profiles Drift

variable {σ : LineLaw} {z s t u v a b r d p q : ℝ} {m n : ℕ}

def rightTest (a d z t : ℝ) (g : Line) : Set Line :=
  {f | ∀ s ∈ Icc 0 t, Drift.gap z (z+s) f + Drift.gap z (z+s) g ≤ a+d*s}

namespace Right

variable {R : ℝ} {f g : Line}

theorem size_nonneg (ha : 0 < a) (hR : 2 ≤ R) (z : ℝ) (j : ℕ) (f : Line) :
    0 ≤ size a R z j f :=
  div_nonneg (abs_nonneg _) (scale_pos ha hR j).le

private theorem drift_width (ha : 0 < a) (hR : 2 ≤ R) (hd : 0 ≤ d)
    (hd' : d*√t ≤ 1) (hj : clock a R n ≤ t) :
    a + d*clock a R n ≤ 2 * scale a R n := by
  have hu := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hj) hd
  have h₀ := clock_nonneg ha hR n
  have h₁ := mul_le_mul_of_nonneg_right (hu.trans hd') (Real.sqrt_nonneg (clock a R n))
  rw [mul_assoc,Real.mul_self_sqrt h₀,one_mul] at h₁
  have h₂ : √(clock a R n) ≤ scale a R n := by
    rw [Real.sqrt_le_iff,clock]
    exact ⟨(scale_pos ha hR _).le, sub_le_self _ (sq_nonneg _)⟩
  linarith [scale_ge ha hR n]

private theorem increment_bound (ha : 0 < a) (hR : 2 ≤ R) (hd : 0 ≤ d)
    (hd' : d*√t ≤ 1) (hn : clock a R (n+1) ≤ t) (hf : f ∈ rightTest a d z t g)
    (hfg : f ∈ active a R z g n) : increment a R z n f ≤ 512 := by
  obtain ⟨h₁,h₂⟩ := hfg
  have hz := scale_pos ha hR n
  have hz' := scale_pos ha hR (n+1)
  rw [size,div_le_iff₀ hz,abs_le] at h₁
  rw [size,div_le_iff₀ hz',abs_le] at h₂
  have ht := (hf _ ⟨clock_nonneg ha hR _,hn⟩).trans (drift_width ha hR hd hd' hn)
  have hw := (clock_width ha hR n).1
  rw [increment,inv_mul_eq_div,div_le_iff₀ (by linarith)]
  unfold Drift.gap at *
  linarith [scale_double ha hR n]

theorem step_lower (ha : 0 < a) (hR : 2 ≤ R) (hd : 0 ≤ d)
    (hd' : d*√t ≤ 1) (hn : clock a R (n+1) ≤ t) (hf : f ∈ rightTest a d z t g) :
    exp (rate * (1 - size a R z n f/64 - size a R z (n+1) g/64)) ≤ step a R z g n f := by
  have h₁ := size_nonneg ha hR z n f
  have h₂ := size_nonneg ha hR z (n+1) g
  unfold step
  split
  next hfg =>
    rw [factor,Set.indicator_of_mem (mem_Iic.mpr (increment_bound ha hR hd hd' hn hf hfg))]
    exact Real.exp_le_exp.mpr (mul_le_of_le_one_right rate_pos.le (by linarith))
  next hfg =>
    rw [Real.exp_le_one_iff]
    apply mul_nonpos_of_nonneg_of_nonpos rate_pos.le
    simp only [active,mem_ofPred_eq,not_and_or,not_le] at hfg
    rcases hfg with h|h <;> linarith

theorem capital_lower (ha : 0 < a) (hR : 2 ≤ R) (hd : 0 ≤ d)
    (hd' : d*√t ≤ 1) (hn : clock a R n ≤ t) (hf : f ∈ rightTest a d z t g)
    (hc : cost a R z n f ≤ 8*n) (hg : cost a R z n g ≤ 8*n) :
    exp (rate * n / 2) ≤ capital a R z g n f := by
  let score (i : Fin n) := rate * (1 - size a R z i.val f/64 - size a R z (i.val+1) g/64)
  calc
    _ ≤ exp (∑ i, score i) := by
      rw [exp_le_exp,mul_div_assoc]
      unfold score
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ rate_pos.le
      rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.sum_div,← Finset.sum_div]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
      linarith [(sum_size ha hR z n f).1,(sum_size ha hR z n g).2]
    _ ≤ _ := by
      rw [exp_sum,capital]
      apply Finset.prod_le_prod₀ (fun i _ => Real.exp_nonneg _)
      intro i _
      exact step_lower ha hR hd hd' (((clock_strict ha hR).monotone i.isLt).trans hn) hf

theorem right_bound (h : Brownian.Law σ 2) (ha : 0 < a) (hR : 2 ≤ R) (hd : 0 ≤ d)
    (hd' : d*√t ≤ 1) (hn : clock a R n ≤ t) (hg : cost a R z n g ≤ 8*n) :
    (σ : Measure Line).real (rightTest a d z t g) ≤ exp (-rate * n / 2) + exp (-6*n) := by
  let A := {f | exp (rate * n / 2) ≤ capital a R z g n f}
  let B := {f | 8*n < cost a R z n f}
  have hs : rightTest a d z t g ⊆ A ∪ B := by
    intro f hf
    rcases le_or_gt (cost a R z n f) (8*n) with hc|hc
    · exact Or.inl (capital_lower ha hR hd hd' hn hf hc hg)
    exact Or.inr hc
  apply ((measureReal_mono hs).trans (measureReal_union_le _ _)).trans
  refine add_le_add ?_ (cost_tail h ha hR z n)
  obtain ⟨hi,hm⟩ := capital_mean h ha hR z g n
  apply le_of_mul_le_mul_left _ (exp_pos (rate * n / 2))
  rw [← exp_add,show rate * n / 2 + -rate * n / 2 = 0 by ring,exp_zero]
  exact (mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ (capital_nonneg a R z g n)) hi _).trans hm

end Right

end
end KPZ.JointLaw.Branch
