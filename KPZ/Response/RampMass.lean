module

public import KPZ.Response.ProbeMoment

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Harris ProbabilityTheory

namespace Ramp

open Exposure

variable {ι : Type*} {n : ℕ} {S : Finset ι} {P : ι → Probe n}
    {B : Box} {D A p : ℝ} {t : ℝ≥0} {F L : Sequence n → ℝ}
    {O : ι → Set (Sequence n)}

def Frequent (n : ℕ) (S : Finset ι) (O : ι → Set (Sequence n)) :=
  {r | ∃ T : Finset ι, T ⊆ S ∧ n ≤ 2*T.card ∧ ∀ i ∈ T, r ∈ O i}

private theorem frequent_sum (B : Box) (t : ℝ≥0) (S : Finset ι)
    (O : ι → Set (Sequence n)) :
    (n:ℝ)/2 * (law B t n).real (Frequent n S O) ≤ ∑ i ∈ S, (law B t n).real (O i) := by
  have hi (E : Set (Sequence n)) : Integrable (hit E) (law B t n) :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (ae_of_all _ fun r => by rw [Real.norm_of_nonneg (hit_bounds E r).1]; exact (hit_bounds E r).2)
  have h : (∫ r, (n:ℝ)/2 * hit (Frequent n S O) r ∂law B t n) ≤
      ∫ r, ∑ i ∈ S, hit (O i) r ∂law B t n := by
    apply integral_mono ((hi _).const_mul _) (integrable_finsetSum _ (fun _ _ => hi _))
    intro r
    dsimp only
    by_cases hr : r ∈ Frequent n S O
    · have hhit : hit (Frequent n S O) r = 1 := Set.indicator_of_mem hr _
      rw [hhit,mul_one]
      obtain ⟨T,hT,hc,ht⟩ := hr
      apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg hT
        (fun _ _ _ => (hit_bounds _ _).1))
      rw [Finset.sum_congr rfl (fun i hi => show hit (O i) r = 1 from
        Set.indicator_of_mem (ht i hi) _),Finset.sum_const,nsmul_eq_mul,mul_one]
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm]
      exact_mod_cast hc
    · rw [show hit (Frequent n S O) r = 0 from Set.indicator_of_notMem hr _,mul_zero]
      exact Finset.sum_nonneg fun _ _ => (hit_bounds _ _).1
  rw [integral_const_mul,integral_finsetSum _ (fun _ _ => hi _)] at h
  simpa only [hit_mean (Set.to_countable _).measurableSet] using h

theorem estimate (h : Overlap S P D) (hs : ∀ i ∈ S, (P i).region ⊆ B)
    (hA : 0 < A) (hp : 0 < p) (hn : 0 < n)
    (ht : ∀ i ∈ S, p ≤ (historyLaw (P i).region t).real (P i).success)
    (hc : ∀ i ∈ S, Panel B t A F L (P i).panel (P i).event (O i)) :
    (law B t n).real (Frequent n S O) ≤ 4 * √(S.card * D) / (p*n) := by
  let R (r : Sequence n) := rise A (F r) (L r)
  have hl (i : ι) (hi : i ∈ S) :
      p*(A/2) * (law B t n).real (O i) ≤
        ∫ r, Probe.signal B t (P i) r * R r ∂law B t n := by
    apply le_trans _ (hc i hi).covariance
    rw [Probe.probability (hs i hi)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (ht i hi)
      (half_pos hA).le) measureReal_nonneg
  have hi (i : ι) (h : i ∈ S) : Integrable (fun r => Probe.signal B t (P i) r * R r) (law B t n) :=
    (hc i h).integrable
  have he := Finset.sum_le_sum hl
  rw [← Finset.mul_sum,← integral_finsetSum _ hi] at he
  have hu : (∫ r, ∑ i ∈ S, Probe.signal B t (P i) r * R r ∂law B t n) ≤
      √(S.card*D) * A := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (h.first hs t) hA.le)
    rw [← integral_mul_const]
    have hI : Integrable (fun r => |total B t S P r|) (law B t n) :=
      Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable (S.card:ℝ)
        (ae_of_all _ fun _ => by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact total_bound _ _ _ _ _)
    apply integral_mono (integrable_finsetSum _ hi) (hI.mul_const A)
    intro r
    dsimp only
    rw [← Finset.sum_mul]
    rcases S.eq_empty_or_nonempty with hS|⟨i,hi⟩
    · simp [hS,total]
    · exact mul_le_mul (le_abs_self _) ((hc i hi).control r).2
        ((hc i hi).control r).1 (abs_nonneg _)
  have hh := (mul_le_mul_of_nonneg_left (frequent_sum B t S O)
    (mul_pos hp (half_pos hA)).le).trans (he.trans hu)
  rw [le_div_iff₀ (by positivity : 0 < p*n)]
  apply le_of_mul_le_mul_right _ hA
  linarith only [hh]

end Ramp

end Response

end
end KPZ
