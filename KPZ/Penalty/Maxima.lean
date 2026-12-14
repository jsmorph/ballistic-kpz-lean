module

public import KPZ.Penalty.Paths

@[expose] public section

namespace KPZ.Penalty

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

variable {Λ m n : ℕ} {x y t : ℤ}

theorem reward_le_gain (Λ : ℕ) (z : Block n) {w : Word n} (hw : x+offset w = y) :
    reward Λ z x w ≤ gain Λ z x y :=
  le_csSup ((Set.toFinite _).image _).bddAbove ⟨w,hw,rfl⟩

theorem gain_attained (Λ : ℕ) (z : Block n) (h : (y-x).natAbs ≤ n) :
    ∃ w : Word n, x+offset w = y ∧ reward Λ z x w = gain Λ z x y := by
  obtain ⟨w,hw⟩ := offset_exists h
  have he : {w : Word n | x+offset w = y}.Nonempty := ⟨w,hw⟩
  exact (he.image (reward Λ z x)).csSup_mem ((Set.toFinite _).image _)

theorem gain_unreachable (Λ : ℕ) (z : Block n) (h : ¬ (y-x).natAbs ≤ n) : gain Λ z x y = 0 := by
  have he : {w : Word n | x+offset w = y} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun w hw => h ?_
    rw [← show x+offset w = y from hw,add_sub_cancel_left]
    exact offset_bound w
  rw [gain,he,Set.image_empty,Real.sSup_empty]

theorem gain_lower (Λ : ℕ) (z : Block n) (x y : ℤ) :
    -(Λ:ℝ)*(y-x).natAbs ≤ gain Λ z x y := by
  by_cases h : (y-x).natAbs ≤ n
  · obtain ⟨w,hw,hl⟩ := path_to Λ z x y h
    exact hl.trans (reward_le_gain Λ z hw)
  · rw [gain_unreachable Λ z h,neg_mul]
    exact neg_nonpos.mpr (by positivity)

theorem gain_bounds (Λ : ℕ) (z : Block n) (x y : ℤ) :
    -(Λ:ℝ)*n ≤ gain Λ z x y ∧ gain Λ z x y ≤ n := by
  by_cases h : (y-x).natAbs ≤ n
  · obtain ⟨w,_,he⟩ := gain_attained Λ z h
    rw [← he]
    exact reward_bounds _ _ _ _
  · rw [gain_unreachable Λ z h,neg_mul]
    exact ⟨neg_nonpos.mpr (by positivity),Nat.cast_nonneg _⟩

@[simp] theorem gain_zero (Λ : ℕ) (z : Block 0) (x y : ℤ) : gain Λ z x y = 0 := by
  simpa [le_antisymm_iff] using (gain_bounds Λ z x y).symm

theorem gain_append (Λ : ℕ) (z : Block m) (z' : Block n)
    (h : (y-x).natAbs ≤ m) (h' : (t-y).natAbs ≤ n) :
    gain Λ z x y + gain Λ z' y t ≤ gain Λ (Fin.append z z') x t := by
  obtain ⟨u,hu,he⟩ := gain_attained Λ z h
  obtain ⟨w,hw,he'⟩ := gain_attained Λ z' h'
  have ha : x + offset (Fin.append u w) = t := by
    rw [offset_append,← add_assoc,hu,hw]
  simpa [reward_append,hu,he,he'] using reward_le_gain Λ (Fin.append z z') ha

theorem reward_le_tilt (Λ : ℕ) (z : Block n) (x : ℤ) (p : ℝ) (w : Word n) :
    reward Λ z x w + p*offset w ≤ tilt Λ z x p :=
  le_csSup (Finite.bddAbove_range _) ⟨w,rfl⟩

theorem tilt_attained (Λ : ℕ) (z : Block n) (x : ℤ) (p : ℝ) :
    ∃ w : Word n, reward Λ z x w + p*offset w = tilt Λ z x p := by
  let : Nonempty (Word n) := ⟨fun _ => .stay⟩
  let f := fun w : Word n => reward Λ z x w + p*offset w
  exact (Set.range_nonempty f).csSup_mem (Set.finite_range f)

theorem gain_le_tilt (Λ : ℕ) (z : Block n) (p : ℝ) (h : (y-x).natAbs ≤ n) :
    gain Λ z x y + p*((y:ℝ)-x) ≤ tilt Λ z x p := by
  obtain ⟨w,rfl,he⟩ := gain_attained Λ z h
  rw [Int.cast_add,add_sub_cancel_left,← he]
  exact reward_le_tilt _ _ _ _ _

theorem tilt_site (Λ : ℕ) (z : Block n) (x : ℤ) (p : ℝ) :
    ∃ y, (y-x).natAbs ≤ n ∧ gain Λ z x y + p*((y:ℝ)-x) = tilt Λ z x p := by
  obtain ⟨w,he⟩ := tilt_attained Λ z x p
  have h : (x+offset w-x).natAbs ≤ n := by rw [add_sub_cancel_left]; exact offset_bound w
  refine ⟨_,h,le_antisymm (gain_le_tilt Λ z p h) ?_⟩
  rw [← he,Int.cast_add,add_sub_cancel_left]
  exact add_le_add (reward_le_gain Λ z rfl) le_rfl

theorem tilt_bounds (Λ : ℕ) (z : Block n) (x : ℤ) (p : ℝ) :
    0 ≤ tilt Λ z x p ∧ tilt Λ z x p ≤ (1+|p|)*n := by
  constructor
  · simpa using (add_le_add (gain_lower Λ z x x) le_rfl).trans
      (gain_le_tilt Λ z p (x := x) (y := x) (by simp))
  · obtain ⟨w,he⟩ := tilt_attained Λ z x p
    have hl : |(offset w:ℝ)| ≤ n := by
      have h : |offset w| ≤ (n:ℤ) := by rw [abs_le]; have := offset_bound w; omega
      exact_mod_cast h
    rw [← he,add_mul,one_mul]
    exact add_le_add (reward_bounds _ _ _ _).2
      ((le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hl (abs_nonneg _)))

@[simp] theorem tilt_zero (Λ : ℕ) (z : Block 0) (x : ℤ) (p : ℝ) : tilt Λ z x p = 0 := by
  simpa [le_antisymm_iff] using (tilt_bounds Λ z x p).symm

@[fun_prop] theorem measurable_gain (Λ n : ℕ) (x y : ℤ) :
    Measurable (fun z : Block n => gain Λ z x y) := by
  simp only [gain,Set.image_eq_range,sSup_range]
  exact Measurable.iSup fun _ => measurable_reward _ _ _

@[fun_prop] theorem measurable_tilt (Λ n : ℕ) (x : ℤ) (p : ℝ) :
    Measurable (fun z : Block n => tilt Λ z x p) := by
  simp only [tilt,sSup_range]
  exact Measurable.iSup fun _ => (measurable_reward _ _ _).add measurable_const

theorem gain_integrable (Λ : ℕ) (x y : ℤ) (μ : Measure (Block n)) [IsFiniteMeasure μ] :
    Integrable (fun z => gain Λ z x y) μ := by
  apply (integrable_const ((1+(Λ:ℝ))*n)).mono' (measurable_gain _ _ _ _).aestronglyMeasurable
  refine Eventually.of_forall fun z => ?_
  rw [Real.norm_eq_abs,abs_le]
  have h := gain_bounds Λ z x y
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n,mul_nonneg (Nat.cast_nonneg (α := ℝ) Λ)
    (Nat.cast_nonneg n)]

theorem tilt_integrable (Λ : ℕ) (x : ℤ) (p : ℝ) (μ : Measure (Block n)) [IsFiniteMeasure μ] :
    Integrable (fun z => tilt Λ z x p) μ := by
  apply (integrable_const ((1+|p|)*n)).mono' (measurable_tilt _ _ _ _).aestronglyMeasurable
  refine Eventually.of_forall fun z => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (tilt_bounds _ z _ _).1]
  exact (tilt_bounds _ _ _ _).2

variable {z z' : Block n}

theorem gain_mono (h : z ≤ z') (Λ : ℕ) (x y : ℤ) : gain Λ z x y ≤ gain Λ z' x y := by
  by_cases hy : (y-x).natAbs ≤ n
  · obtain ⟨w,hw,he⟩ := gain_attained Λ z hy
    rw [← he]
    exact (reward_mono h Λ x w).trans (reward_le_gain _ _ hw)
  · rw [gain_unreachable Λ z hy,gain_unreachable Λ z' hy]

theorem tilt_mono (h : z ≤ z') (Λ : ℕ) (x : ℤ) (p : ℝ) : tilt Λ z x p ≤ tilt Λ z' x p := by
  obtain ⟨w,he⟩ := tilt_attained Λ z x p
  rw [← he]
  exact (add_le_add (reward_mono h Λ x w) le_rfl).trans (reward_le_tilt _ _ _ _ _)

theorem gain_change (i : Fin n) (h : ∀ j, j ≠ i → z j = z' j) (Λ : ℕ) (x y : ℤ) :
    |gain Λ z x y - gain Λ z' x y| ≤ 1+Λ := by
  by_cases hy : (y-x).natAbs ≤ n
  · obtain ⟨u,hu,he⟩ := gain_attained Λ z hy
    obtain ⟨w,hw,he'⟩ := gain_attained Λ z' hy
    rw [abs_le]
    constructor
    · linarith [(abs_le.mp (reward_change i h Λ x w)).1,reward_le_gain Λ z hw]
    · linarith [(abs_le.mp (reward_change i h Λ x u)).2,reward_le_gain Λ z' hu]
  · rw [gain_unreachable Λ z hy,gain_unreachable Λ z' hy,sub_self,abs_zero]
    positivity

theorem tilt_change (i : Fin n) (h : ∀ j, j ≠ i → z j = z' j) (Λ : ℕ) (x : ℤ) (p : ℝ) :
    |tilt Λ z x p - tilt Λ z' x p| ≤ 1+Λ := by
  obtain ⟨u,he⟩ := tilt_attained Λ z x p
  obtain ⟨w,he'⟩ := tilt_attained Λ z' x p
  rw [abs_le]
  constructor
  · linarith [(abs_le.mp (reward_change i h Λ x w)).1,reward_le_tilt Λ z x p w]
  · linarith [(abs_le.mp (reward_change i h Λ x u)).2,reward_le_tilt Λ z' x p u]

end
end KPZ.Penalty
