module

public import KPZ.Gain.Hits

@[expose] public section

namespace KPZ.Gain

open MeasureTheory ProbabilityTheory Filter Real
open scoped ENNReal
noncomputable section

open scoped BigOperators

variable {n : ℕ} {K T : Type*} [Fintype T]

abbrev Coord (n : ℕ) (K : Type*) := (Fin n × K) ⊕ (Fin n × K)

def row : Coord n K → Fin n := Sum.elim Prod.fst Prod.fst

def rowMask (s : Finset (Fin n × K)) (i : Fin n) : Set (Coord n K) :=
  hide s ∩ row ⁻¹' {i}

def single (k : Fin n → K) (i : Fin n) : Set (Coord n K) := {Sum.inl (i,k i)}

def Within (S : Fin n → Set (Coord n K)) : Prop :=
  ∀ i, S i ⊆ row ⁻¹' {i}

theorem rowMask_within (s : Finset (Fin n × K)) : Within (rowMask s) :=
  fun _ => Set.inter_subset_right

theorem single_within (k : Fin n → K) : Within (single k) :=
  fun _ => Set.singleton_subset_iff.mpr rfl

variable {X : Coord n K → Type*} [∀ i, MeasurableSpace (X i)]
  {μ : ∀ i, Measure (X i)} {F : T → (∀ i, X i) → ℝ}
  {J a C L u d : ℝ}

def SmallChanges (μ : ∀ i, Measure (X i)) (F : T → (∀ i, X i) → ℝ)
    (a C u : ℝ) : Prop :=
  ∀ S : Fin n → Set (Coord n K), Within S →
    (∑ i, cost μ F (S i)) ≤ a*n + C*∑ i, chance μ F (S i) u

def hit (μ : ∀ i, Measure (X i)) (F : T → (∀ i, X i) → ℝ) (b : Fin n × K) :=
  chance μ F {Sum.inl b} 0

variable [Fintype K]

def busy (p : Fin n × K → ℝ) (J : ℝ) : Finset (Fin n × K) := by
  classical
  exact Finset.univ.filter fun b => J < ∑ k, p (b.1,k)

theorem mem_busy {p : Fin n × K → ℝ} {b : Fin n × K} :
    b ∈ busy p J ↔ J < ∑ k, p (b.1,k) := by
  simp [busy]

theorem weight_sum {w : Fin n × K → ℝ} (hw : ∀ i, (∑ k, w (i,k)) ≤ 1) :
    ∑ b, w b ≤ n := by
  rw [Fintype.sum_prod_type]
  exact (Finset.sum_le_sum (fun i _ => hw i)).trans_eq (by simp)

theorem busy_weight {p w : Fin n × K → ℝ} (hp : ∀ b, 0 ≤ p b)
    (hw : ∀ i, (∑ k, w (i,k)) ≤ 1) (hJ : 0 < J) :
    J * ∑ b ∈ busy p J, w b ≤ ∑ b, p b := by
  classical
  rw [busy, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases h : J < ∑ k, p (i,k)
  · simp only [h, ite_true]
    exact (mul_le_of_le_one_right hJ.le (hw i)).trans h.le
  · simp only [h, ite_false, Finset.sum_const_zero, mul_zero]
    exact Finset.sum_nonneg fun _ _ => hp _

omit [Fintype K] in
theorem chance_anti [∀ i, IsProbabilityMeasure (μ i)] {S : Set (Coord n K)} (hu : 0 ≤ u) :
    chance μ F S u ≤ chance μ F S 0 :=
  Finset.expect_le_expect fun _ _ => measureReal_mono
    (fun _ h => hu.trans_lt h) (measure_ne_top _ _)

end
end KPZ.Gain
