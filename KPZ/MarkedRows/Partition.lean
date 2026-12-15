module

public import KPZ.MarkedRows.Kernel

@[expose] public section

namespace KPZ.MarkedRows

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real

abbrev Table (n : ℕ) := Fin n → ℤ → ℝ

variable {u b : ℝ} {n : ℕ}

def hit (u v : ℝ) := if u < v then (1:ℝ) else 0

theorem hit_mem (u v : ℝ) : hit u v ∈ Set.Icc (0:ℝ) 1 := by
  unfold hit
  split <;> simp

@[fun_prop] theorem measurable_hit (u : ℝ) : Measurable (hit u) :=
  measurable_const.ite (measurableSet_lt measurable_const measurable_id) measurable_const

def tail (Y : Table (n+1)) : Table n := fun i => Y i.succ

@[fun_prop] theorem measurable_tail : Measurable (tail (n := n)) := by
  unfold tail
  fun_prop

/-- Sum over all choices of visited rows and marked sites in those rows. -/
def partition (u b : ℝ) : {n : ℕ} → Table n → ℤ → ℝ
  | 0, _, _ => 1
  | _+1, Y, x => partition u b (tail Y) x +
      ∑' z, jump b x z * (hit u (Y 0 z) * partition u b (tail Y) z)

@[fun_prop] theorem measurable_partition (u b : ℝ) (n : ℕ) (x : ℤ) :
    Measurable (fun Y : Table n => partition u b Y x) := by
  induction n generalizing x with
  | zero => simp only [partition]; exact measurable_const
  | succ n ih =>
    simp only [partition]
    exact ((ih x).comp measurable_tail).add <| Measurable.tsum fun z =>
      measurable_const.mul (((measurable_hit u).comp
        ((measurable_pi_apply z).comp (measurable_pi_apply 0))).mul ((ih z).comp measurable_tail))

theorem partition_lower (u b : ℝ) (Y : Table n) (x : ℤ) : 1 ≤ partition u b Y x := by
  induction n generalizing x with
  | zero => simp [partition]
  | succ n ih =>
    rw [partition]
    exact le_add_of_le_of_nonneg (ih _ x) (tsum_nonneg fun z =>
      mul_nonneg (jump_pos _ _ _).le (mul_nonneg (hit_mem _ _).1
        (zero_le_one.trans (ih (tail Y) z))))

private theorem bounds (hb : 0 < b) {M : ℝ} {F : ℤ → ℝ} (x : ℤ) (A : ℤ → ℝ)
    (hF : ∀ z, 0 ≤ F z) (hM : ∀ z, F z ≤ M) :
    Summable (fun z => jump b x z * (hit u (A z)*F z)) ∧
    (∑' z, jump b x z * (hit u (A z)*F z)) ≤ (∑' z, jump b x z)*M := by
  have hl (z : ℤ) : 0 ≤ jump b x z * (hit u (A z)*F z) :=
    mul_nonneg (jump_pos _ _ _).le (mul_nonneg (hit_mem _ _).1 (hF _))
  have hu (z : ℤ) : jump b x z * (hit u (A z)*F z) ≤ jump b x z*M :=
    mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (hF z) (hit_mem _ _).2).trans (hM z)) (jump_pos _ _ _).le
  have hs := (jump_summable hb x).mul_right M
  have hi := Summable.of_nonneg_of_le hl hu hs
  rw [← tsum_mul_right]
  exact ⟨hi,hi.tsum_le_tsum hu hs⟩

theorem partition_upper (hb : 0 < b) (hb' : b ≤ 1) (u : ℝ) (Y : Table n) (x : ℤ) :
    partition u b Y x ≤ (1+4*exp 1/b)^n := by
  induction n generalizing x with
  | zero => simp [partition]
  | succ n ih =>
    rw [partition]
    have h := (bounds (u := u) hb x (Y 0) (fun z =>
      zero_le_one.trans (partition_lower u b (tail Y) z)) (ih (tail Y))).2
    exact (add_le_add (ih (tail Y) x) (h.trans (mul_le_mul_of_nonneg_right
      (jump_sum hb hb' x) (by positivity)))).trans_eq (by rw [pow_succ];ring)

theorem partition_summable (hb : 0 < b) (hb' : b ≤ 1) (u : ℝ) (Y : Table (n+1)) (x : ℤ) :
    Summable (fun z => jump b x z * (hit u (Y 0 z)*partition u b (tail Y) z)) :=
  (bounds hb x (Y 0) (fun z => zero_le_one.trans (partition_lower u b (tail Y) z))
    (partition_upper hb hb' u (tail Y))).1

end
end KPZ.MarkedRows
