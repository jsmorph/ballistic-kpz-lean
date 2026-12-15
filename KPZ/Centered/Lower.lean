module

public import KPZ.Centered.Charge
public import KPZ.Centered.Classification

@[expose] public section

namespace KPZ.Centered

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields Fields.Contact PressureBlocks PressureBlocks.Dyad Real

variable {t : ℝ≥0} {C D K u : ℝ} {ω : Slice}

def Lower (t : ℝ≥0) (D C u : ℝ) (ω : Slice) : Prop :=
  ∀ x y : ℤ, |(x:ℝ)| ≤ D * spatialWidth t → passageScore x y ω ≠ ⊥ →
    reference t (y-x) ≤ C*(Q0 t x y ω + C*u*beta t)

theorem measurable_lower (t : ℝ≥0) (D C u : ℝ) :
    MeasurableSet {ω | Lower t D C u ω} := by
  have h : {ω | Lower t D C u ω} =
      ⋂ (x : ℤ) (y : ℤ) (_ : |(x:ℝ)| ≤ D * spatialWidth t),
        {ω | passageScore x y ω = ⊥} ∪
        {ω | reference t (y-x) ≤ C*(Q0 t x y ω + C*u*beta t)} := by
    ext ω
    simp only [Set.mem_iInter,Set.mem_union,Set.mem_ofPred_eq,Lower]
    simp [imp_iff_not_or]
  rw [h]
  exact MeasurableSet.iInter fun x => MeasurableSet.iInter fun y => MeasurableSet.iInter fun _ =>
    (measurable_unreachable _ _).union (measurableSet_le measurable_const
      (measurable_const.mul ((measurable_Q0 _ _ _).add measurable_const)))

private theorem geometric_sum (n : ℕ) :
    ∑ i ∈ Finset.range (n+1), (2:ℝ)^i ≤ 2*2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,pow_succ]
    linarith

private theorem sum_charges {j₀ n : ℕ} {α : ℝ} (hD : 1 ≤ D) (hu : 1 ≤ u)
    (ht : (2:ℝ)^n ≤ t)
    (hf : ∀ j ≥ j₀, ∀ t : ℝ≥0, (2:ℝ)^j ≤ t →
      ∀ D u : ℝ, 1 ≤ D → 1 ≤ u →
        (clocks t).real {ω | ¬Charge t α j D K u ω} ≤ 7*D*exp (-u)/((t:ℝ)/2^j)) :
    (clocks t).real (⋃ j ∈ Finset.Icc j₀ n, {ω | ¬Charge t α j D K u ω}) ≤
      14*D*exp (-u) := by
  have hp := zero_lt_one.trans_le hD
  have ht₀ : 0 < (t:ℝ) := lt_of_lt_of_le (by positivity) ht
  apply (measureReal_biUnion_finset_le _ _).trans
  apply le_trans (b := ∑ j ∈ Finset.Icc j₀ n, (7*D*exp (-u)/t)*((2:ℝ)^j))
  · apply Finset.sum_le_sum
    intro j hj
    obtain ⟨hj,hj'⟩ := Finset.mem_Icc.mp hj
    rw [div_mul_eq_mul_div,← div_div_eq_mul_div]
    exact hf j hj t ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj').trans ht) D u hD hu
  rw [← Finset.mul_sum,div_mul_eq_mul_div,div_le_iff₀ ht₀]
  have hsum : ∑ j ∈ Finset.Icc j₀ n, (2:ℝ)^j ≤ 2*(t:ℝ) := by
    apply le_trans _ ((geometric_sum n).trans (mul_le_mul_of_nonneg_left ht zero_le_two))
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
    intro j hj
    exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (Finset.mem_Icc.mp hj).2)
  linarith only [mul_le_mul_of_nonneg_left hsum (show 0 ≤ 7*D*exp (-u) by positivity)]

namespace Regime

variable (R : Regime)
include R

theorem lower :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ D u : ℝ, 1 ≤ D → 1 ≤ u →
      (clocks t).real {ω | ¬Lower t D C u ω} ≤ 14*D*exp (-u) := by
  obtain ⟨K,hK,hf⟩ := charge_tail R.A
  obtain ⟨j₀,hj₀⟩ := eventually_atTop.mp (hf.and R.envelope)
  obtain ⟨P,hP,hp⟩ := R.classification (zero_lt_one.trans_le hK) j₀
  let C := max P (3*K*R.K+1)
  have hC : P ≤ C := le_max_left _ _
  have hC' : 3*K*R.K+1 ≤ C := le_max_right _ _
  have hk := zero_lt_one.trans_le hK
  have hr := zero_lt_one.trans_le R.hK
  have hC₀ : 1 ≤ C := hP.trans hC
  refine ⟨C,hC₀,?_⟩
  filter_upwards [hp,eventually_ge_atTop ((2:ℝ≥0)^j₀)] with t hp ht D u hD hu
  have ht₀ : (2:ℝ)^j₀ ≤ t := by exact_mod_cast ht
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near
    ((one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans ht₀) (by norm_num : (1:ℝ) < 2)
  have h₀ (j : ℕ) (hj : (2:ℝ)^j ≤ t) : j ≤ n :=
    Nat.lt_succ_iff.mp ((pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp (hj.trans_lt hn'))
  have hu₀ := zero_lt_one.trans_le hu
  have hb := beta_pos t
  have ha (j : ℕ) (hj : j₀ ≤ j) (hj' : (2:ℝ)^j ≤ t) :
      amplitude R.α j ≤ R.K*beta t :=
    (hj₀ j hj).2.trans (mul_le_mul_of_nonneg_left
      (beta_mono (by positivity) (by exact_mod_cast hj')) hr.le)
  apply le_trans _ (sum_charges hD hu hn (K := K) (α := R.α) (fun j h => (hj₀ j h).1))
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hw
  by_contra he
  have hg (j : ℕ) (hj : j₀ ≤ j) (hj' : (2:ℝ)^j ≤ t) : Charge t R.α j D K u ω :=
    by_contra fun h => he (Set.mem_iUnion₂.mpr ⟨j,Finset.mem_Icc.mpr ⟨hj,h₀ j hj'⟩,h⟩)
  apply hw
  intro x y hx hy
  have h₁ : beta t ≤ Q0 t x y ω + C*u*beta t := by
    have hl := (hg n (h₀ _ ht₀) hn x y hx hy).1
    have hm : (t:ℝ)/2^n ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      rw [pow_succ'] at hn'
      exact hn'.le
    have h₂ := mul_le_mul_of_nonneg_left
      (show u+(t:ℝ)/2^n ≤ 3*u by linarith) hk.le
    have h₃ := mul_le_mul h₂ (ha n (h₀ _ ht₀) hn) (amplitude_pos _ _).le (by positivity)
    linarith only [h₃,hl,mul_le_mul_of_nonneg_right hC' (mul_pos hu₀ hb).le,
      le_mul_of_one_le_left hb.le hu]
  apply le_trans _ (mul_le_mul_of_nonneg_right hC (hb.le.trans h₁))
  rcases hp (y-x) with h|⟨j,hj,hj',hd,h⟩
  · exact h.trans (mul_le_mul_of_nonneg_left h₁ (zero_le_one.trans hP))
  rw [mul_assoc] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hP)
  apply ((hg j hj hj' x y hx hy).2 (by rwa [Int.cast_sub] at hd)).trans
  apply add_le_add le_rfl
  have h₂ := mul_le_mul_of_nonneg_left (ha j hj hj') (mul_pos hk hu₀).le
  have h₃ : K*R.K ≤ C := by linarith [mul_pos hk hr]
  linarith only [h₂,mul_le_mul_of_nonneg_right h₃ (mul_pos hu₀ hb).le]

end Regime

end
end KPZ.Centered
