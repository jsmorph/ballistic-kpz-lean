module

public import KPZ.Response.IndependentRows

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

open Trials

namespace Shell

def series : ℝ := ∑' z : ℤ, exp (-(z.natAbs:ℝ))

def share (z : ℤ) := exp (-(z.natAbs:ℝ)) / series

def fee (k : ℝ) (z : ℤ) := exp (k * (2*(z.natAbs:ℝ)+1))

theorem summable : Summable (fun z : ℤ => exp (-(z.natAbs:ℝ))) := by
  simpa [summable_int_iff_summable_nat_and_neg] using
    (And.intro summable_exp_neg_nat summable_exp_neg_nat)

theorem series_pos : 0 < series :=
  summable.tsum_pos (fun _ => (exp_pos _).le) 0 (exp_pos _)

theorem share_nonneg (z : ℤ) : 0 ≤ share z := div_nonneg (exp_pos _).le series_pos.le

variable {M : ℕ} {d : Fin M → ℤ} {k : ℝ} {A : Fin M → Set Pair}

theorem shares (hd : Function.Injective d) : ∑ i, share (d i) ≤ 1 := by
  have he := summable.sum_le_tsum (Finset.univ.image d) (fun _ _ => (exp_pos _).le)
  rw [Finset.sum_image hd.injOn] at he
  simp only [share,← Finset.sum_div]
  exact (div_le_one series_pos).mpr he

private theorem cost (hd : Function.Injective d) (hk : 0 < k) (A : Fin M → Set Pair)
    (u : Pair) :
    exp (k * total A u) ≤ 1 + ∑ i, (A i).indicator (fun _ => fee k (d i)) u := by
  classical
  let I := Finset.univ.filter (fun i => u ∈ A i)
  have hn (i : Fin M) (_ : i ∈ Finset.univ) :
      0 ≤ (A i).indicator (fun _ => fee k (d i)) u :=
    Set.indicator_nonneg (fun _ _ => (exp_pos _).le) _
  by_cases hi : I.Nonempty
  · obtain ⟨j,hj,hmax⟩ := I.exists_max_image (fun i => (d i).natAbs) hi
    have hh : I.card ≤ (window 0 (d j).natAbs).card :=
      Finset.card_le_card_of_injOn d (fun i hi => mem_window.mpr (by
        rw [sub_zero]
        exact hmax i hi)) hd.injOn
    rw [window_card] at hh
    have hh' : (total A u:ℝ) ≤ 2*((d j).natAbs:ℝ)+1 := by
      change (I.card:ℝ) ≤ _
      exact_mod_cast hh
    have he := Finset.single_le_sum hn (Finset.mem_univ j)
    rw [Set.indicator_of_mem (Finset.mem_filter.mp hj).2] at he
    exact ((exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh' hk.le)).trans he).trans
      (le_add_of_nonneg_left zero_le_one)
  · have hh : total A u = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hi)
    rw [hh,Nat.cast_zero,mul_zero,exp_zero]
    exact le_add_of_nonneg_right (Finset.sum_nonneg hn)

theorem moment (hd : Function.Injective d) (hk : 0 < k)
    (hm : ∀ i, MeasurableSet (A i))
    (hp : ∀ i, freshLaw.real (A i) ≤ share (d i) / fee k (d i)) :
    ∫ u, exp (k * total A u) ∂freshLaw ≤ exp 1 := by
  let F := fun i => (A i).indicator (fun _ => fee k (d i))
  have hi (i) (_ : i ∈ Finset.univ) : Integrable (F i) freshLaw :=
    (integrable_const _).indicator (hm i)
  have hf := (integrable_const (μ := freshLaw) (1:ℝ)).add (integrable_finsetSum _ hi)
  have ht : Measurable (fun u => exp (k * total A u)) :=
    (measurable_const.mul
      ((measurable_of_countable (fun m : ℕ => (m:ℝ))).comp (measurable_total hm))).exp
  have hn : 0 ≤ᵐ[freshLaw] fun u => exp (k * total A u) := ae_of_all _ fun _ => (exp_pos _).le
  have hc := ae_of_all freshLaw (cost hd hk A)
  have h₁ := hf.mono_nonneg ht.aestronglyMeasurable hn hc
  refine (integral_mono_ae h₁ hf hc).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) (integrable_finsetSum _ hi),integral_finsetSum _ hi,
    integral_const,probReal_univ,one_smul]
  refine (add_le_add le_rfl (le_trans ?_ (shares hd))).trans (add_one_le_exp 1)
  refine Finset.sum_le_sum fun i _ => ?_
  unfold F
  rw [integral_indicator_const _ (hm i),smul_eq_mul]
  exact (le_div_iff₀ (exp_pos _)).mp (hp i)

end Shell

end Coordinates

end Response

end
end KPZ
