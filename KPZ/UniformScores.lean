module

public import KPZ.Interior

@[expose] public section

namespace KPZ

open MeasureTheory Filter Real Topology
open scoped NNReal ENNReal
noncomputable section

def interiorFailure (q t C : ℝ) :=
  {ω : Slice | ∃ x : ℤ, |(x : ℝ)| ≤ q*t ∧ ¬ Accurate x t C ω}

theorem interiorFailure_measurable (q t C : ℝ) : MeasurableSet (interiorFailure q t C) := by
  unfold interiorFailure
  simp only [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun x =>
    (measurableSet_setOfPred.mpr measurable_const).inter (measurable_accurate x t C).compl

theorem interior_eventually {q A : ℝ} (hq : q < 1) (hA : 0 < A) :
    ∀ᶠ t : ℝ≥0 in atTop, (clocks t).real (interiorFailure q t (scoreFactor q A + 2)) ≤
      6*(t : ℝ)^(-A) := by
  have htend := NNReal.tendsto_coe_atTop.mpr tendsto_id
  have h₁ := htend.eventually (shapeError_eventually (timeFactor A) zero_lt_one)
  have h₂ := htend.eventually (shapeError_eventually (scoreFactor q A) (sub_pos.mpr hq))
  filter_upwards [h₁,h₂,htend.eventually (eventually_ge_atTop 2)] with t ht₁ ht₂ ht
  simp only [id_eq,one_mul] at ht₁ ht₂ ht
  have hp : 0 < (t : ℝ) := by linarith
  let B := (window 0 ⌊(t : ℝ)⌋₊).filter fun x : ℤ => |(x : ℝ)| ≤ q*t
  let F := fun x : ℤ => {ω | ¬ Accurate x t (scoreFactor q A + 2) ω}
  have hsub : interiorFailure q t (scoreFactor q A + 2) ⊆ ⋃ x ∈ B, F x := by
    rintro ω ⟨x,hx,he⟩
    have hm : x ∈ window 0 ⌊(t : ℝ)⌋₊ := by
      rw [mem_window,sub_zero]
      exact Nat.le_floor (by rw [cast_abs_int]; exact hx.trans (mul_lt_of_lt_one_left hp hq).le)
    exact Set.mem_iUnion.mpr ⟨x,Set.mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨hm,hx⟩,he⟩⟩
  have hcard : (B.card : ℝ) ≤ 3*t := by
    have hm := Finset.card_le_card (Finset.filter_subset
      (fun x : ℤ => |(x : ℝ)| ≤ q*t) (window 0 ⌊(t : ℝ)⌋₊))
    rw [window_card] at hm
    apply le_trans (Nat.cast_le.mpr hm)
    push_cast
    linarith [Nat.floor_le hp.le]
  apply (measureReal_mono hsub (measure_ne_top _ _)).trans
  apply (measureReal_biUnion_finset_le _ _).trans
  calc
    _ ≤ ∑ _ ∈ B, 2*(t : ℝ)^(-(A+1)) := Finset.sum_le_sum fun _ hx =>
      interior_point hq hA ht ht₁ ht₂ (Finset.mem_filter.mp hx).2
    _ ≤ 3*t * (2*(t : ℝ)^(-(A+1))) := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 6*(t : ℝ)^(-A) := by
      rw [show -(A+1) = -A-1 by ring,rpow_sub hp,rpow_one]
      field_simp
      ring

theorem interior_scores {q A : ℝ} (hq : q < 1) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ≥0, 2 ≤ (t : ℝ) →
      (clocks t).real (interiorFailure q t C) ≤ C * (t : ℝ)^(-A) := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (interior_eventually hq hA)
  let C := max (scoreFactor q A + 2) (max 6 ((T : ℝ)^A))
  have h₁ : scoreFactor q A + 2 ≤ C := le_max_left _ _
  have h₂ : 6 ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have h₃ : (T : ℝ)^A ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨C,by linarith,fun t ht => ?_⟩
  have hp : 0 < (t : ℝ) := by linarith
  rcases le_total T t with h|h
  · apply le_trans _ ((hT t h).trans (mul_le_mul_of_nonneg_right h₂ (by positivity)))
    refine measureReal_mono ?_ (measure_ne_top _ _)
    rintro ω ⟨x,hx,he⟩
    exact ⟨x,hx,fun ha => he (ha.mono h₁)⟩
  · apply (measureReal_mono (Set.subset_univ _)).trans
    rw [probReal_univ,rpow_neg hp.le,← div_eq_mul_inv,one_le_div (by positivity)]
    exact (rpow_le_rpow hp.le (NNReal.coe_le_coe.mpr h) hA.le).trans h₃

theorem free_lower {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ≥0, 2 ≤ (t : ℝ) →
      (clocks t).real {ω | (seed 0 ω : ℝ) < speed*t - C * shapeError t} ≤ C * (t : ℝ)^(-A) := by
  obtain ⟨C,hC,hh⟩ := interior_scores zero_lt_one hA
  refine ⟨C,hC,fun t ht => le_trans ?_ (hh t ht)⟩
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [finite_depth t] with ω hd
  intro h
  refine ⟨0,by simp,?_⟩
  rintro ⟨k,hk,he⟩
  have hl : (k : ℝ) ≤ seed 0 ω := Nat.cast_le.mpr ((passageScore_eq.mp hk).le_seed (hd 0))
  rw [Int.cast_zero,scoreShape_zero] at he
  apply (show (seed 0 ω : ℝ) < speed*t - C * shapeError t from h).not_ge
  linarith [(abs_le.mp he).1]

end
end KPZ
