module

public import KPZ.Range.DiscrepancyPower
public import KPZ.MarkedRows.First

@[expose] public section

namespace KPZ.Range

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Centered
variable {s : ℝ≥0} {A r ξ q p η ε δ R V U C u a b d D z : ℝ} {ω : Slice} {k n : ℕ}

theorem adjusted_tail (hD : 0 < D) :
    A*D^r*exp (-(adjust r u D)) = A*exp (-u)*(1/D^2) := by
  rw [adjust,neg_add,exp_add,exp_neg ((r+2)*log D),mul_comm (r+2),← rpow_def_of_pos hD,rpow_add hD,rpow_two]
  have h := rpow_pos_of_pos hD r
  field_simp

theorem reciprocal_sum (n : ℕ) : ∑ i : Fin n, (1:ℝ)/((i.val:ℝ)+2)^2 ≤ 1 := by
  let f (k : ℕ) := (1:ℝ)/(k+1:ℝ)
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (1:ℝ)/((k:ℝ)+2)^2)]
  refine le_trans (Finset.sum_le_sum (g := fun k => f k-f (k+1)) ?_) ?_
  · intro i _
    unfold f
    push_cast
    rw [add_assoc,one_add_one_eq_two]
    field_simp
    linarith
  rw [Finset.sum_range_sub' f]
  exact (sub_le_self _ (by unfold f; positivity)).trans_eq (by simp [f])

def tests (s : ℝ≥0) (A q r ξ : ℝ) (n : ℕ) (u : ℝ) (ω : Slice) :=
  ∀ k : Fin n, StrongPair s (k.val+2) (A*adjust r u (k.val+2)^q) ξ ω

theorem measurable_tests (s : ℝ≥0) (A q r ξ : ℝ) (n : ℕ) (u : ℝ) :
    MeasurableSet {ω | tests s A q r ξ n u ω} := by
  unfold tests
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun _ => measurable_everyPair _ _ _ _

theorem tests_bound (hA : 1 ≤ A) (hr : 1 ≤ r) (hu : 1 ≤ u)
    (h₀ : adjust r u ((n:ℝ)+2) ≤ (s:ℝ)^d)
    (h : ∀ D u : ℝ, 1 ≤ D → 1 ≤ u → u ≤ (s:ℝ)^d →
      (clocks s).real {ω | ¬StrongPair s D (A*u^q) ξ ω} ≤ A*D^r*exp (-u)) :
    (clocks s).real {ω | ¬tests s A q r ξ n u ω} ≤ A*exp (-u) := by
  let E := fun k : Fin n =>
    {ω | ¬StrongPair s (k.val+2) (A*adjust r u (k.val+2)^q) ξ ω}
  have he (k : Fin n) :
      (clocks s).real (E k) ≤ A*exp (-u)*(1/((k.val:ℝ)+2)^2) := by
    have hk : 1 ≤ (k.val:ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) k.val]
    have h₁ : 1 ≤ adjust r u (k.val+2) :=
      hu.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (log_nonneg hk)))
    have h₂ : adjust r u (k.val+2) ≤ (s:ℝ)^d := by
      refine le_trans ?_ h₀
      unfold adjust
      gcongr
      exact k.isLt.le
    exact (h _ _ hk h₁ h₂).trans_eq (adjusted_tail (by positivity))
  apply le_trans _ ((measureReal_iUnion_fintype_le E).trans
    ((Finset.sum_le_sum (fun i _ => he i)).trans ?_))
  · exact measureReal_mono fun _ h' => Set.mem_iUnion.mpr (not_forall.mp h')
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right (by positivity) (reciprocal_sum n)

theorem truncated_mark (hA : 1 ≤ A) (P : ℝ → Slice → Prop)
    (hm : ∀ u, MeasurableSet {ω | P u ω})
    (ht : ∀ u : ℝ, 1 ≤ u → u ≤ V → (clocks s).real {ω | ¬P u ω} ≤ A*exp (-u)) :
    ∃ Y : Slice → ℝ, Measurable Y ∧ (∀ ω, 1 ≤ Y ω) ∧
      (∀ u : ℝ, 1 ≤ u → (clocks s).real {ω | u < Y ω} ≤ A*exp 1*exp (-u)) ∧
      ∀ ω, Y ω ≤ V → P (Y ω) ω := by
  let Q (k : ℕ) (ω : Slice) := 1 ≤ k ∧ ((k:ℝ) ≤ V → P k ω)
  obtain ⟨I,hi,h⟩ := MarkedRows.select_first Q (fun k =>
    (MeasurableSet.const (1 ≤ k)).inter ((MeasurableSet.const _).imp (hm k)))
  obtain ⟨n,hn⟩ := exists_nat_gt (max 1 V)
  have h₀ : 1 ≤ n := by exact_mod_cast ((le_max_left _ _).trans hn.le : (1:ℝ) ≤ n)
  have h₁ (ω : Slice) : Q (I ω) ω :=
    (h ω n ⟨h₀,fun he => ((le_max_right _ _).trans_lt hn).not_ge he |>.elim⟩).2
  refine ⟨fun ω => I ω,(measurable_of_countable (fun k : ℕ => (k:ℝ))).comp hi,
    fun ω => by change (1:ℝ) ≤ I ω; exact_mod_cast (h₁ ω).1,?_,fun ω => (h₁ ω).2⟩
  intro u hu
  have hu' : 1 ≤ ⌊u⌋₊ := Nat.le_floor (by simpa using hu)
  have hl : 1 ≤ (⌊u⌋₊:ℝ) := by exact_mod_cast hu'
  have h₂ : (clocks s).real {ω | ¬Q ⌊u⌋₊ ω} ≤ A*exp (-(⌊u⌋₊:ℝ)) := by
    by_cases hv : (⌊u⌋₊:ℝ) ≤ V
    · simpa [Q,hu',hv] using ht _ hl hv
    simp only [Q,hu',hv,false_implies,and_self,not_true_eq_false,Set.ofPred_false,measureReal_empty]
    positivity
  apply le_trans _ (h₂.trans ?_)
  · refine measureReal_mono ?_
    intro ω hw he
    exact not_lt_of_ge ((Nat.cast_le.mpr (h ω _ he).1).trans
      (Nat.floor_le (zero_le_one.trans hu))) hw
  rw [mul_assoc,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_monotone (by linarith [Nat.lt_floor_add_one u]))
    (zero_le_one.trans hA)

end
end KPZ.Range
