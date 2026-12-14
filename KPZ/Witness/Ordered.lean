module

public import KPZ.Witness.Ticks

@[expose] public section

namespace KPZ.Witness

open MeasureTheory Filter
open scoped ENNReal
noncomputable section

abbrev Test (X : Type*) := ℕ → List X → Prop

variable {X : Type*}

def Extensible (T : Test X) :=
  ∀ a (u w v : List X), T (a + u.length) w → T a (u ++ w ++ v)

def Ordered : List (Test X) → Test X
  | [], _, _ => True
  | T :: S, a, w => ∃ u v : List X, w = u ++ v ∧ T a u ∧ Ordered S (a + u.length) v

def stop (T : Test X) (a k : ℕ) : Set (List X) :=
  {w | T a (w.take k) ∧ ∀ i < k, ¬T a (w.take i)}

variable {T : Test X} {S R : List (Test X)} {a k : ℕ} {w : List X}

theorem Extensible.left (h : Extensible T) (a : ℕ) (u : List X)
    (hw : T (a+u.length) w) : T a (u ++ w) := by
  simpa using h a u w [] hw

theorem Extensible.right (h : Extensible T) (hw : T a w) (v : List X) : T a (w ++ v) := by
  simpa using h a [] w v (by simpa using hw)

theorem ordered_extensible (h : ∀ U ∈ S, Extensible U) : Extensible (Ordered S) := by
  induction S with
  | nil => exact fun _ _ _ _ _ => trivial
  | cons T S ih =>
    intro a u w v hw
    obtain ⟨x,y,rfl,hx,hy⟩ := hw
    have hy' := (ih (fun U hU => h U (List.mem_cons_of_mem _ hU))).right hy v
    refine ⟨u++x,y++v,by simp [List.append_assoc],(h T List.mem_cons_self).left a u hx,?_⟩
    simpa [add_assoc] using hy'

theorem Ordered.append {u v : List X} (hR : ∀ U ∈ R, Extensible U)
    (hu : Ordered S a u) (hv : Ordered R (a+u.length) v) :
    Ordered (S++R) a (u++v) := by
  induction S generalizing a u with
  | nil => exact (ordered_extensible hR).left a u hv
  | cons T S ih =>
    obtain ⟨x,y,rfl,hx,hy⟩ := hu
    refine ⟨x,y++v,by rw [List.append_assoc],hx,ih hy ?_⟩
    simpa [add_assoc] using hv

theorem stop_take (T : Test X) (a k : ℕ) (w : List X) : w.take k ∈ stop T a k ↔ w ∈ stop T a k := by
  simp only [stop,Set.mem_ofPred_eq,List.take_take,min_self]
  exact and_congr_right fun _ => forall_congr' fun i => forall_congr' fun hi => by
    rw [min_eq_left (Nat.le_of_lt hi)]

theorem stop_disjoint (T : Test X) (a : ℕ) (s : Set ℕ) : s.PairwiseDisjoint (stop T a) := by
  intro i _ j _ h
  apply Set.disjoint_left.mpr
  intro w hi hj
  rcases lt_or_gt_of_ne h with hl|hl
  · exact hj.2 i hl hi.1
  · exact hi.2 j hl hj.1

theorem stop_subset (h : Extensible T) (a k : ℕ) : stop T a k ⊆ {w | T a w} := by
  intro w hw
  simpa using h.right hw.1 (w.drop k)

theorem first_stop (h : T a w) : ∃ k ≤ w.length, w ∈ stop T a k := by
  classical
  have hu : ∃ k : ℕ, T a (w.take k) := ⟨w.length,by simpa using h⟩
  exact ⟨Nat.find hu,Nat.find_min' hu (by simpa using h),Nat.find_spec hu,
    fun _ hk => Nat.find_min hu hk⟩

theorem Ordered.first (hS : ∀ U ∈ S, Extensible U) (h : Ordered (T::S) a w) :
    ∃ k ≤ w.length, w ∈ stop T a k ∧ Ordered S (a+k) (w.drop k) := by
  obtain ⟨u,v,rfl,hu,hv⟩ := h
  obtain ⟨k,hk,hs⟩ := first_stop hu
  refine ⟨k,by rw [List.length_append]; omega,?_,?_⟩
  · rw [← stop_take,List.take_append_of_le_length hk,stop_take]
    exact hs
  · rw [List.drop_append_of_le_length hk]
    apply (ordered_extensible hS).left
    rw [List.length_drop,add_assoc,Nat.add_sub_of_le hk]
    exact hv

variable [MeasurableSpace X] [Countable X] [DiscreteMeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {n : ℕ}

theorem Extensible.drop_le (h : Extensible T) (μ : Measure X) [IsProbabilityMeasure μ]
    (a : ℕ) (hk : k ≤ n) :
    (ticks μ (n-k)).real {v | T (a+k) v} ≤ (ticks μ n).real {w | T a w} := by
  rw [← (drop_ticks μ hk).measureReal_preimage (s := {v | T (a+k) v})
    MeasurableSet.of_discrete.nullMeasurableSet]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [ticks_length μ n] with w hw
  intro hv
  have he : (w.take k).length = k := by simp [hw,min_eq_left hk]
  simpa using h.left a (w.take k) (w := w.drop k) (by rw [he]; exact hv)

theorem stop_sum_le (h : Extensible T) (μ : Measure X) [IsProbabilityMeasure μ] (n a : ℕ) :
    ∑ k ∈ Finset.range (n+1), (ticks μ n).real (stop T a k) ≤
      (ticks μ n).real {w | T a w} := by
  rw [← measureReal_biUnion_finset (stop_disjoint T a _) (fun _ _ => .of_discrete)]
  exact measureReal_mono (Set.iUnion₂_subset fun k _ => stop_subset h a k)

theorem ordered_le {p : ℝ} (hp : 0 ≤ p) (hS : ∀ T ∈ S, Extensible T)
    (hP : ∀ T ∈ S, (ticks μ n).real {w | T a w} ≤ p) :
    (ticks μ n).real {w | Ordered S a w} ≤ p^S.length := by
  induction S generalizing a n with
  | nil => simp [Ordered,probReal_univ]
  | cons T S ih =>
    have hm : ∀ U ∈ S, Extensible U := fun U hU => hS U (List.mem_cons_of_mem _ hU)
    let E (k : ℕ) := {w | w ∈ stop T a k ∧ Ordered S (a+k) (w.drop k)}
    have he (k : ℕ) (hk : k ∈ Finset.range (n+1)) :
        (ticks μ n).real (E k) ≤ (ticks μ n).real (stop T a k) * p^S.length := by
      have hl := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      have hu := prefix_independent μ hl (stop T a k) {w | Ordered S (a+k) w} (stop_take _ _ _)
      refine hu.le.trans (mul_le_mul_of_nonneg_left (ih hm ?_) measureReal_nonneg)
      exact fun U hU => ((hm U hU).drop_le μ a hl).trans (hP U (List.mem_cons_of_mem _ hU))
    have hf : (ticks μ n).real {w | Ordered (T::S) a w} ≤
        (ticks μ n).real (⋃ k ∈ Finset.range (n+1), E k) := by
      apply ENNReal.toReal_mono (measure_ne_top _ _)
      apply measure_mono_ae
      filter_upwards [ticks_length μ n] with w hw
      intro h
      obtain ⟨k,hk,hs⟩ := Ordered.first hm h
      exact Set.mem_iUnion₂.mpr ⟨k,Finset.mem_range.mpr (by omega),hs⟩
    apply ((hf.trans (measureReal_biUnion_finset_le _ _)).trans (Finset.sum_le_sum he)).trans
    rw [← Finset.sum_mul,List.length_cons,pow_succ']
    exact mul_le_mul_of_nonneg_right
      ((stop_sum_le (hS T List.mem_cons_self) μ n a).trans (hP T List.mem_cons_self))
      (pow_nonneg hp _)

end
end KPZ.Witness
