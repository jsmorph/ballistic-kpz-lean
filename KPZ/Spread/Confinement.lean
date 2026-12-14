module

public import KPZ.Spread.Cut

@[expose] public section

namespace KPZ.Spread

open MeasureTheory ProbabilityTheory Filter Real
open scoped NNReal ENNReal
noncomputable section

variable {t : ℝ≥0} {h C : ℝ} {R : ℕ} {x : ℤ}

def unconfined (R : ℕ) : Set Slice := {ω | best (ω (window 0 R)) 0 ≠ seed 0 ω}

theorem CutGap.neg (hg : CutGap t h x) : CutGap t h (-x) := by
  simpa [CutGap,neg_div,loss_even] using hg

theorem CutGap.any_score (hg : CutGap t h x) (hh : 0 < h) (hu : h ≤ t)
    {n : ℕ} (hn : speed*t-h ≤ n) :
    (clocks t).real (⋃ k ∈ Finset.range (n+1), Spread.through x k (n-k)) ≤
      ((n:ℝ)+1)*(2*cutError t h) := by
  apply (measureReal_biUnion_finset_le _ _).trans
  have hk (k : ℕ) (hk : k ∈ Finset.range (n+1)) : speed*t-h ≤ (k:ℝ)+(n-k:ℕ) := by
    rw [← Nat.cast_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
    exact hn
  apply (Finset.sum_le_sum fun k hk' => hg.through hh hu (hk k hk')).trans
  simp [nsmul_eq_mul]

theorem confinement (hg : CutGap t h R) (hh : 0 < h) (hu : h ≤ t) :
    (clocks t).real (unconfined R) ≤
      (clocks t).real {ω | (seed 0 ω : ℝ) < speed*t-h} +
        4*(speed*t+2)*cutError t h := by
  let n := ⌈speed*t-h⌉₊
  have hl : speed*t-h ≤ n := Nat.le_ceil _
  have hn : (n:ℝ) < speed*t-h+1 := Nat.ceil_lt_add_one
    (sub_nonneg.mpr (hu.trans (le_mul_of_one_le_left t.coe_nonneg speed_lower)))
  let D (x : ℤ) := ⋃ k ∈ Finset.range (n+1), through x k (n-k)
  have he : (clocks t).real (D R ∪ D (-R : ℤ)) ≤ 4*(speed*t+2)*cutError t h := by
    apply (measureReal_union_le _ _).trans
    apply (add_le_add (hg.any_score hh hu hl) (hg.neg.any_score hh hu hl)).trans
    linarith only [mul_le_mul_of_nonneg_right (by linarith : (n:ℝ)+1 ≤ speed*t+2)
      (show 0 ≤ cutError t h from (exp_pos _).le)]
  apply le_trans _ ((measureReal_union_le _ _).trans (add_le_add le_rfl he))
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [clocks_consistent t,finite_depth t] with ω hc hd
  intro hω
  by_cases h₀ : (seed 0 ω : ℝ) < speed*t-h
  · exact Or.inl h₀
  obtain ⟨x,hx,k,hk,hp⟩ := exit_through hc (hd 0) hω (Nat.ceil_le.mpr (not_lt.mp h₀))
  have hm : ω ∈ D x := Set.mem_iUnion₂.mpr ⟨k,Finset.mem_range.mpr (by omega),hp⟩
  rcases (by omega : x = R ∨ x = -(R:ℤ)) with rfl|rfl
  · exact Or.inr (Or.inl hm)
  · exact Or.inr (Or.inr hm)

theorem cutError_small (ht : 2 ≤ (t:ℝ)) (hc : 8*speed ≤ C) :
    cutError t (C*shapeError t) ≤ (t:ℝ)^(-(2:ℝ)) := by
  have hv := speed_pos
  have hp : (0:ℝ) < t := by linarith
  have hl := log_nonneg (show 1 ≤ (t:ℝ) by linarith)
  have hl' := log_le_log hp (by linarith : (t:ℝ) ≤ 2*t)
  rw [cutError,rpow_def_of_pos hp,exp_le_exp,div_le_iff₀ (by positivity),
    mul_pow,shapeError,sq_sqrt (mul_nonneg hp.le (hl.trans hl'))]
  have hg : 32*speed^2*log t ≤ C^2*log (2*t) :=
    mul_le_mul (by nlinarith) hl' hl (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_right hg hp.le]

theorem unconfined_tail :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ R : ℕ,
      CutGap t (C*shapeError t) R → (clocks t).real (unconfined R) ≤ A / t := by
  obtain ⟨L,hL,hl⟩ := free_lower (by norm_num : (0:ℝ) < 2)
  have hv := speed_pos
  let C := L+8*speed
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C,L+4*(speed+1),hc,by positivity,?_⟩
  filter_upwards [(NNReal.tendsto_coe_atTop.mpr tendsto_id).eventually (eventually_ge_atTop 2),
    (NNReal.tendsto_coe_atTop.mpr tendsto_id).eventually (shapeError_eventually C zero_lt_one)]
    with t ht hu R hg
  have ht' : 2 ≤ (t:ℝ) := ht
  have hp : (0:ℝ) < t := by linarith
  have he := shapeError_pos (show 1 ≤ (t:ℝ) by linarith)
  rw [one_mul] at hu
  apply (confinement hg (mul_pos hc he) hu).trans
  have hf : (clocks t).real {ω | (seed 0 ω:ℝ) < speed*t-C*shapeError t} ≤
      L * (t:ℝ)^(-(2:ℝ)) := by
    apply le_trans _ (hl t ht')
    refine measureReal_mono ?_
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    apply lt_of_lt_of_le hω
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right
      (show L ≤ C by unfold C; linarith) he.le) _
  apply (add_le_add hf (mul_le_mul_of_nonneg_left
    (cutError_small ht' (by unfold C; linarith)) (by positivity))).trans
  rw [rpow_neg hp.le,rpow_two,← add_mul,← div_eq_mul_inv]
  rw [div_le_div_iff₀ (by positivity) hp]
  apply le_trans (mul_le_mul_of_nonneg_right
    (by nlinarith : L + 4*(speed*(t:ℝ)+2) ≤ (L+4*(speed+1))*t) hp.le)
  exact le_of_eq (by ring)

end
end KPZ.Spread
