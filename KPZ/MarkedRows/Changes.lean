module

public import KPZ.MarkedRows.Estimate
public import KPZ.Gain.Increases

@[expose] public section

namespace KPZ.Gain

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open MarkedRows
open scoped BigOperators

variable {n M N : ℕ} {s : ℝ≥0} {K : Type} [Fintype K] {P : Range.Partition s K}
  {v δ α : ℝ} {S : Fin n → Set (Coord n K)}

def Coding.coupling (c : Coding P N v δ α) (m : Fin M) (hS : Within S) :
    Coupling (c.inputs n) s n where
  old p := c.frame m p.1
  new p := c.frame m (fresh (⋃ i, S i) p)
  replace i p := c.frame m (fresh (S i) p)
  old_law := c.initial n m
  new_law := c.renew _ _
  replace_law i := c.renew (S i) m
  same i p := congrArg (relabel (Equiv.addRight (column s m))) (c.same_row hS i p)
  other i _ hj := c.other_row m (hS i) hj

theorem small_changes {a : ℝ} (ha : 0 < a) :
    ∃ L u : ℝ, 0 < L ∧ 0 < u ∧ ∀ n : ℕ, 1 ≤ n → ∀ᶠ s : ℝ≥0 in atTop,
      ∀ {K : Type} [Fintype K] {P : Range.Partition s K} {M N : ℕ} [NeZero M]
      {v δ α : ℝ} (c : Coding P N v δ α),
      SmallChanges (c.μ n) (c.costFn (M:=M)) a L u := by
  obtain ⟨L,u,hL,hu,h⟩ := Coupling.changes.{0} ha
  refine ⟨L,u,hL,hu,fun n hn => ?_⟩
  filter_upwards [h n hn] with s hs K _ P M N _ v δ α c S hS
  have he (m : Fin M) :
      (∑ i, ∫ p, rise (c.costFn m) (S i) p ^ 2 ∂c.inputs n) ≤
        a*n + L * ∑ i, (c.inputs n).real {p | u < rise (c.costFn m) (S i) p} :=
    hs (c.coupling m hS)
  have hh := Finset.expect_le_expect (s := Finset.univ) fun m _ => he m
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,
    ← Finset.mul_expect,Finset.expect_sum_comm,Finset.expect_sum_comm] at hh
  exact hh

end
end KPZ.Gain
