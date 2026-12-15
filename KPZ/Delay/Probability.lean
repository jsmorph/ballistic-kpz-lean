module

public import KPZ.Delay.Offers

@[expose] public section

namespace KPZ.Delay

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

variable {M U H L : ℕ} {d j : ℤ} {p q r : History} {i : Bool} {b : ℝ}

def old (M : ℕ) := restrict (window 0 M)

theorem old_law (M : ℕ) (t : ℝ≥0) :
    MeasurePreserving (old M) (historyLaw (extended M) t) (historyLaw (window 0 M) t) :=
  ⟨.of_discrete,restrict_historyLaw (Finset.subset_insert _ _) _⟩

@[simp] theorem old_append (M : ℕ) (r s : History) : old M (r ++ s) = old M r ++ old M s :=
  restrict_append _ _ _

def Pay (M : ℕ) (d : ℤ) (b : ℝ) (r : History) :=
  maximum d b (old M r) + 1/2 ≤ lagged d b (relabel M d b [] r)

def Changes (M : ℕ) (d : ℤ) (p r q : History) :=
  Change d (old M p) (old M r) (old M q)

theorem price_union (hd : 0 < d) (hM : U + H ≤ M) (p q : History) (L : ℕ) :
    (historyLaw (window 0 M) 1).real {r | Change d p r q ∧ Grade d U (p ++ (r ++ q))} ≤
      (historyLaw (window 0 M) 1).real (Trouble U H L) +
        2 * cost L * ∑ z ∈ window 0 U,
          (historyLaw (extended M) 1).real {w | Won d (half z) M p w q} := by
  refine (measureReal_mono (benefits hd p q) (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add_right ?_ _))
  let F := fun i => ⋃ z ∈ window 0 U, Benefit d U H L p q i z
  have hh (i : Bool) :
      (historyLaw (window 0 M) 1).real (F i) ≤ cost L * ∑ z ∈ window 0 U,
          (historyLaw (extended M) 1).real {w | Won d (half z) M p w q} := by
    rw [Finset.mul_sum]
    apply (measureReal_biUnion_finset_le _ _).trans
    exact Finset.sum_le_sum (fun z _ => ring_cost hd hM p q i (half z) L)
  have h := (measureReal_biUnion_finset_le (μ := historyLaw (window 0 M) 1)
      Finset.univ F).trans (Finset.sum_le_sum fun i _ => hh i)
  simpa only [F,Finset.mem_univ,Set.iUnion_true,Finset.sum_const,Finset.card_univ,Fintype.card_bool,
    nsmul_eq_mul,Nat.cast_ofNat,mul_assoc] using h

theorem price_bound (hd : 0 < d) (hM : U + H ≤ M) (p q : History) (L : ℕ) :
    (historyLaw (extended M) 1).real {w | Changes M d p w q ∧ Grade d U (old M (p ++ (w ++ q)))} ≤
      (historyLaw (window 0 M) 1).real (Trouble U H L) +
        2 * cost L * ∑ z ∈ window 0 U,
          (historyLaw (extended M) 1).real {w | Changes M d p w q ∧ Pay M d (half z) (p ++ (w ++ q))} := by
  have h := price_union hd hM (old M p) (old M q) L
  rw [← (old_law M 1).measureReal_preimage MeasurableSet.of_discrete.nullMeasurableSet] at h
  simp only [old_append,Changes]
  apply h.trans
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (by have := cost_pos L; positivity)
  refine Finset.sum_le_sum fun z _ => measureReal_mono ?_
  rintro w ⟨h₁,h₂⟩
  refine ⟨h₁,?_⟩
  rw [Pay,old_append,old_append]
  exact h₂ p q rfl rfl

end
end KPZ.Delay
