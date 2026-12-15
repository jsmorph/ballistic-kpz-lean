module

public import KPZ.Response.ShellLoss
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

namespace Shell

variable {D M : ℕ} {N : ℝ≥0} {k : ℝ} {s : Fin D → Set Tile} {d : Fin D → Fin M → ℤ}
  {E : Fin D → Fin M → Set Points}

def all (E : Fin D → Fin M → Set Points) (j : Fin M) := {p | ∀ i, p ∈ E i j}

private theorem failed (E : Fin D → Fin M → Set Points) (c : Center × Center) (u : Pair) :
    total (fun j => (all E j)ᶜ) (packPair (c,u)) ≤
      ∑ i, total (fun j => sectionAt (E i j)ᶜ c) u := by
  simp only [total,Finset.card_filter]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  refine Finset.sum_le_sum fun j _ => ?_
  split
  next h =>
    have hh : ¬ ∀ i, packPair (c,u) ∈ E i j := h
    obtain ⟨i,hi⟩ := not_forall.mp hh
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    rw [ite_eq_left (show u ∈ sectionAt (E i j)ᶜ c from hi)]
  next => exact Nat.zero_le _

/-- The probability of missing over one percent of the radii.
The D shells are independent, with no independence in the second index. -/
theorem frequency (hk : 0 < k) (hd : ∀ i, Function.Injective (d i))
    (hs : Pairwise fun i j => Disjoint (s i) (s j))
    (hm : ∀ i j, MeasurableSet (E i j)) (ha : ∀ i j, Outside (s i)ᶜ (E i j))
    (h : ∀ i j, Rare N (E i j)ᶜ (share (d i j) / fee k (d i j))) :
    Rare N (Frequent 100 (all E))ᶜ (exp ((D:ℝ)-k*M/100)) := by
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (h i))] with c hc
  let A := fun i j => sectionAt (E i j)ᶜ c
  let f := fun i u => k * total (A i) u
  have hA (i j) : MeasurableSet (A i j) := sectionAt_measurable (hm i j).compl c
  have hf (i) : Local (s i) (f i) := by
    intro u v hu hv
    have he : total (A i) u = total (A i) v := by
      unfold total
      congr 1
      refine Finset.filter_congr fun j _ => ?_
      exact not_congr (iff_of_eq (Local.section (ha i j) c hu hv))
    exact congrArg (fun m : ℕ => k*m) he
  have hf' (i) : Measurable (f i) := measurable_const.mul
    ((measurable_of_countable (fun m : ℕ => (m:ℝ))).comp (measurable_total (hA i)))
  have hb (i u) : f i u ≤ k*M := by
    refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) hk.le
    exact (Finset.card_filter_le _ _).trans_eq (by simp)
  have ht := local_sum_tail hs hf hf' hb
    (fun i => moment (hd i) hk (hA i) (hc i)) (k*M/100)
  rw [Fintype.card_fin] at ht
  refine (measureReal_mono ?_).trans ht
  intro u hu
  change ¬ 100 * total (fun j => (all E j)ᶜ) (packPair (c,u)) ≤ M at hu
  have hh : M ≤ 100 * ∑ i, total (A i) u :=
    (not_le.mp hu).le.trans (Nat.mul_le_mul_left 100 (failed E c u))
  have hh' : (M:ℝ) ≤ 100 * ∑ i, (total (A i) u:ℝ) := by exact_mod_cast hh
  change k*M/100 ≤ ∑ i, k * total (A i) u
  rw [← Finset.mul_sum]
  linarith only [mul_le_mul_of_nonneg_left hh' hk.le]

/-- The threshold in (plg-tail) can be chosen uniformly over the
integer difference z of the shell and radius indices. -/
theorem threshold {H γ : ℝ} (hH : 0 < H) (hγ : 0 < γ) (hk : 0 < k) :
    ∃ Z : ℝ, 1 ≤ Z ∧ ∀ z : ℤ,
      H * exp (-(Z * exp (γ*z.natAbs))) ≤ share z / fee k z := by
  let Z := 1 + |log (H*series)| + k + (2*k+1)/γ
  have h₀ : 1 ≤ Z := by unfold Z; linarith [abs_nonneg (log (H * series)),
    show 0 ≤ (2*k+1)/γ by positivity]
  refine ⟨Z,h₀,fun z => ?_⟩
  have h₁ : log (H*series) + k ≤ Z := by
    unfold Z
    linarith only [le_abs_self (log (H*series)),show 0 ≤ (2*k+1)/γ by positivity]
  have h₂ : 2*k+1 ≤ Z*γ := by
    rw [← div_le_iff₀ hγ]
    unfold Z
    linarith only [hk,abs_nonneg (log (H*series))]
  have hs := series_pos
  rw [share,fee,le_div_iff₀ (exp_pos _),le_div_iff₀ hs]
  calc
    _ = exp (log (H*series) + (-(Z * exp (γ*z.natAbs))) +
        k*(2*(z.natAbs:ℝ)+1)) := by
      rw [exp_add,exp_add,exp_log (mul_pos hH hs)]
      ring
    _ ≤ _ := exp_le_exp.mpr (by
      linarith only [h₁,mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) z.natAbs),
        mul_le_mul_of_nonneg_left (add_one_le_exp (γ*z.natAbs)) (zero_le_one.trans h₀)])

theorem remote {d : Fin M → ℤ} {E : Fin M → Set Points} {B : ℕ} {I : Finset (Fin M)}
    (hk : 0 < k) (hd : Function.Injective d)
    (h : ∀ j, Rare N (E j)ᶜ (share (d j) / fee k (d j)))
    (hb : ∀ j ∈ I, B ≤ 2*(d j).natAbs+1) :
    Rare N {p | ∃ j ∈ I, p ∉ E j} (exp (-(k*B))) := by
  filter_upwards [ae_all_iff.mpr h] with c hc
  let A := fun j => sectionAt (E j)ᶜ c
  have he : sectionAt {p | ∃ j ∈ I, p ∉ E j} c = ⋃ j ∈ I, A j := by
    ext u
    simp [A,sectionAt]
  rw [he]
  refine (measureReal_biUnion_finset_le I A).trans ?_
  calc
    _ ≤ ∑ j ∈ I, share (d j) / exp (k*B) := by
      refine Finset.sum_le_sum fun j hj => (hc j).trans ?_
      exact div_le_div_of_nonneg_left (share_nonneg _) (exp_pos _)
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hb j hj) hk.le))
    _ ≤ 1 / exp (k*B) := by
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right
        ((Finset.sum_le_univ_sum_of_nonneg (fun j => share_nonneg (d j))).trans (shares hd))
        (exp_pos _).le
    _ = exp (-(k*B)) := by rw [one_div,exp_neg]

end Shell

end Coordinates

end Response

end
end KPZ
