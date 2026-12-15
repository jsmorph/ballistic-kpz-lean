module

public import KPZ.Response.IndependentRows
public import KPZ.Response.Frequent

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

open Trials
open scoped Classical

variable {M : ℕ} {s : Fin M → Set Tile} {a : Fin M → Set Points}
  {N : ℝ≥0} {k : ℝ} {c : Center × Center}

private def cost (k : ℝ) (A : Set Pair) (u : Pair) := if u ∈ A then k else 0

private theorem cost_moment {A : Set Pair} (hm : MeasurableSet A)
    (h : freshLaw.real A ≤ exp (-k)) : ∫ u, exp (cost k A u) ∂freshLaw ≤ exp 1 := by
  have he : (fun u => exp (cost k A u)) =
      fun u => A.indicator (fun _ => exp k - 1) u + 1 := by
    funext u
    by_cases hu : u ∈ A <;> simp [cost,hu]
  have hh := mul_le_mul_of_nonneg_right h (exp_pos k).le
  rw [← exp_add,neg_add_cancel,exp_zero] at hh
  rw [he,integral_add ((integrable_const _).indicator hm) (integrable_const _),
    integral_indicator_const _ hm,smul_eq_mul,integral_const,probReal_univ,one_smul]
  linarith only [hh,measureReal_nonneg (μ := freshLaw) (s := A),add_one_le_exp 1]

private theorem count_tail (hk : 0 < k)
    (hs : Pairwise fun i j => Disjoint (s i) (s j))
    (ha : ∀ i, Outside (s i)ᶜ (a i)) (hm : ∀ i, MeasurableSet (a i))
    (h : ∀ i, freshLaw.real (sectionAt (a i) c) ≤ exp (-k)) :
    freshLaw.real {u | M ≤ 200 * total a (packPair (c,u))} ≤ exp ((M:ℝ)-k*M/200) := by
  let f := fun i => cost k (sectionAt (a i) c)
  have hf (i) : Local (s i) (f i) := by
    intro u v hu hv
    have he := Local.section (ha i) c hu hv
    exact if_congr (iff_of_eq he) rfl rfl
  have hme (i) : Measurable (f i) :=
    Measurable.ite (sectionAt_measurable (hm i) c) measurable_const measurable_const
  have hb (i u) : f i u ≤ k := by unfold f cost; split <;> first | exact le_rfl | exact hk.le
  have he (i) : ∫ u, exp (f i u) ∂freshLaw ≤ exp 1 :=
    cost_moment (sectionAt_measurable (hm i) c) (h i)
  have ht := local_sum_tail hs hf hme hb he (k*M/200)
  rw [Fintype.card_fin] at ht
  refine (measureReal_mono ?_).trans ht
  intro u hu
  change M ≤ 200 * total a (packPair (c,u)) at hu
  change k*M/200 ≤ ∑ i, f i u
  have hh : ∑ i, f i u = k * total a (packPair (c,u)) := by
    simp only [f,cost,total,Finset.card_filter,Nat.cast_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      by_cases hi : packPair (c,u) ∈ a i <;> simp [sectionAt,hi]
  rw [hh]
  have hM : (M:ℝ) ≤ 200 * total a (packPair (c,u)) := by exact_mod_cast hu
  linarith only [mul_le_mul_of_nonneg_left hM hk.le]

private def pick (P : Fin M → Prop) (a : Fin M → Set Points) (i : Fin M) :=
  if P i then (a i)ᶜ else ∅

private theorem pick_tail (hk : 0 < k) (P : Fin M → Prop)
    (hs : ∀ i j, i ≠ j → P i → P j → Disjoint (s i) (s j))
    (ha : ∀ i, Outside (s i)ᶜ (a i)) (hm : ∀ i, MeasurableSet (a i))
    (h : ∀ i, freshLaw.real (sectionAt (a i)ᶜ c) ≤ exp (-k)) :
    freshLaw.real {u | M ≤ 200 * total (pick P a) (packPair (c,u))} ≤
      exp ((M:ℝ)-k*M/200) := by
  refine count_tail (s := fun i => if P i then s i else ∅) hk ?_ ?_ ?_ ?_
  · intro i j hij
    by_cases hi : P i <;> by_cases hj : P j <;> simp [hi,hj]
    exact hs i j hij hi hj
  · intro i
    by_cases hi : P i
    · simp only [pick,hi,ite_true]
      exact fun _ _ he => not_congr (ha i he)
    · simp only [pick,hi,ite_false]
      exact fun _ _ _ => Iff.rfl
  · intro i
    unfold pick
    split
    · exact (hm i).compl
    · exact MeasurableSet.empty
  · intro i
    unfold pick
    split
    · exact h i
    · simpa [sectionAt] using (exp_pos (-k)).le

/-- Independence within each parity of the dyadic indices suffices for
the four-row tests and (plex-safe). -/
theorem row_frequency (hk : 0 < k)
    (hs : ∀ i j : Fin M, i ≠ j → i.val%2 = j.val%2 → Disjoint (s i) (s j))
    (ha : ∀ i, Outside (s i)ᶜ (a i)) (hm : ∀ i, MeasurableSet (a i))
    (h : ∀ i, Rare N (a i)ᶜ (exp (-k))) :
    Rare N (Frequent 100 a)ᶜ (2*exp ((M:ℝ)-k*M/200)) := by
  filter_upwards [ae_all_iff.mpr h] with c hc
  let P := fun i : Fin M => i.val%2 = 0
  let Q := fun i : Fin M => ¬ P i
  have hP := pick_tail hk P (fun i j hij hi hj => hs i j hij (hi.trans hj.symm)) ha hm hc
  have hQ := pick_tail hk Q (fun i j hij hi hj => hs i j hij (by unfold Q P at *; omega))
    ha hm hc
  rw [two_mul]
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add hP hQ))
  intro u hu
  let p := packPair (c,u)
  have he : total (fun i => (a i)ᶜ) p = total (pick P a) p + total (pick Q a) p := by
    simp only [total,Finset.card_filter,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by by_cases hi : P i <;> simp [pick,Q,hi]
  change ¬ 100 * total (fun i => (a i)ᶜ) p ≤ M at hu
  change M ≤ 200 * total (pick P a) p ∨ M ≤ 200 * total (pick Q a) p
  omega

end Coordinates

end Response

end
end KPZ
