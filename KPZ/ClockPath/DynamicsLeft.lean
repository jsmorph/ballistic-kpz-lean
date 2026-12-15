module

public import KPZ.ClockPath.Basic

@[expose] public section

namespace KPZ.ClockPath

open Filter Topology
noncomputable section

def left (w : ℝ → Slice) (t : ℝ) : Slice := fun B =>
  (w t B).take (sSup ((fun u => (w u B).length) '' Set.Iio t))

def Rings (w : ℝ → Slice) (t : ℝ) (i : ℤ) : Prop :=
  (left w t {i}).length < (w t {i}).length

structure Dynamics (w : ℝ → Slice) : Prop where
  left_limit : ∀ t B, ∀ᶠ u in 𝓝[<] t, w u B = left w t B
  consistent_left : ∀ t, Consistent (left w t)
  step : ∀ t, w t = left w t ∨
    ∃ i : ℤ, ∀ B, w t B = left w t B ++ (if i ∈ B then [i] else [])
  unique : ∀ t, Set.Subsingleton {i | Rings w t i}
  stabilizes : ∀ (T : ℝ) (i : ℤ), ∃ n : ℕ, ∀ t ≤ T, ∀ B : Box, window i n ⊆ B →
    evolve (1 : ℕ) (fun _ => 0) (w t B) i = height i (w t) ∧
    evolve (1 : ℕ) (fun _ => 0) (left w t B) i = height i (left w t)
  monotone : ∀ i, Monotone (fun t => height i (w t))
  right : ∀ t i, ∀ᶠ u in 𝓝[>] t, height i (w u) = height i (w t)
  left_height : ∀ t i, ∀ᶠ u in 𝓝[<] t, height i (w u) = height i (left w t)
  update : ∀ t i, height i (w t) = if (left w t {i}).length < (w t {i}).length then
    max (max (height (i-1) (left w t)) (height i (left w t) + 1)) (height (i+1) (left w t))
    else height i (left w t)

variable {w : ℝ → Slice}

theorem left_limit (h : Regular w) (t : ℝ) (B : Box) :
    ∀ᶠ u in 𝓝[<] t, w u B = left w t B := by
  let S := (fun u => (w u B).length) '' Set.Iio t
  have hb : BddAbove S := by
    refine ⟨(w t B).length,?_⟩
    rintro _ ⟨u,hu,rfl⟩
    exact (h.prefix (le_of_lt hu) B).length_le
  obtain ⟨u,hu,he⟩ := Nat.sSup_mem (show S.Nonempty from (Set.nonempty_Iio).image _) hb
  change (w u B).length = sSup S at he
  have hh : w u B = left w t B := by
    change w u B = (w t B).take (sSup S)
    rw [← he]
    exact List.prefix_iff_eq_take.mp (h.prefix (le_of_lt hu) B)
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds (show u < t from hu)).filter_mono nhdsWithin_le_nhds] with v hv huv
  rw [← hh]
  apply Eq.symm
  apply (h.prefix huv.le B).eq_of_length_le
  rw [he]
  exact le_csSup hb ⟨v,hv,rfl⟩

theorem consistent_left (h : Regular w) (t : ℝ) : Consistent (left w t) := by
  intro A B hab
  obtain ⟨u,ha,hb⟩ := ((left_limit h t A).and (left_limit h t B)).exists
  rw [← ha,← hb]
  exact h.consistent u A B hab

theorem left_prefix (w : ℝ → Slice) (t : ℝ) (B : Box) :
    (left w t B).IsPrefix (w t B) := List.take_prefix _ _

private theorem step_box (h : Regular w) (hs : Simple w) (t : ℝ) (B : Box) :
    w t B = left w t B ∨ ∃ i, w t B = left w t B ++ [i] := by
  obtain ⟨u,hu,hb⟩ := ((left_limit h t B).and (hs t B)).exists
  obtain ⟨r,hr⟩ := left_prefix w t B
  rw [hu,← hr,List.length_append] at hb
  match r with
  | [] => exact .inl (by simpa using hr.symm)
  | [i] => exact .inr ⟨i,hr.symm⟩
  | i::j::r => simp only [List.length_cons] at hb; omega

private theorem project_step (h : Regular w) {t : ℝ} {A B : Box} (ha : A ⊆ B)
    {i : ℤ} (hi : w t B = left w t B ++ [i]) :
    w t A = left w t A ++ (if i ∈ A then [i] else []) := by
  rw [← h.consistent t A B ha,hi,restrict_append,consistent_left h t A B ha,
    restrict_cons,restrict_nil]

theorem step (h : Regular w) (hs : Simple w) (t : ℝ) :
    w t = left w t ∨ ∃ i : ℤ, ∀ B, w t B = left w t B ++ (if i ∈ B then [i] else []) := by
  by_cases ht : w t = left w t
  · exact .inl ht
  obtain ⟨A,ha⟩ := Function.ne_iff.mp ht
  obtain ⟨i,hi⟩ := (step_box h hs t A).resolve_left ha
  refine .inr ⟨i,fun B => ?_⟩
  rcases step_box h hs t (A ∪ B) with he|⟨j,hj⟩
  · exact (ha (by rw [← h.consistent t A (A ∪ B) Finset.subset_union_left,he,
      consistent_left h t A (A ∪ B) Finset.subset_union_left])).elim
  have hj' := project_step h Finset.subset_union_left hj
  rw [hi] at hj'
  by_cases hjA : j ∈ A
  · simp [hjA] at hj'
    subst j
    exact project_step h Finset.subset_union_right hj
  simp [hjA] at hj'

theorem unique (h : Regular w) (hs : Simple w) (t : ℝ) :
    Set.Subsingleton {i | Rings w t i} := by
  intro i hi j hj
  change Rings w t i at hi
  change Rings w t j at hj
  rcases step h hs t with ht|⟨k,hk⟩
  · simp [Rings,ht] at hi
  have he (a : ℤ) (ha : Rings w t a) : k = a := by
    by_contra hn
    simp [Rings,hk {a},hn] at ha
  exact (he i hi).symm.trans (he j hj)

end
end KPZ.ClockPath
