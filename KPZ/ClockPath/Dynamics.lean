module

public import KPZ.ClockPath.DynamicsLeft

@[expose] public section

namespace KPZ.ClockPath

open Filter Topology

variable {w : ℝ → Slice}

private theorem local_height {ω : Slice} (hc : Consistent ω) {i : ℤ} {n : ℕ}
    (hn : ∀ B, depth (reverse ω B) i ≤ n) {B : Box} (hb : window i n ⊆ B) :
    evolve (1 : ℕ) (fun _ => 0) (ω B) i = height i ω := by
  have hr : Consistent (reverse ω) := by
    intro A C ha
    unfold reverse
    rw [← hc A C ha]
    exact List.filter_reverse
  have hd : FiniteDepth (reverse ω) i := ⟨n,hn⟩
  rw [height_reversal,Function.comp_apply]
  suffices best (reverse ω B) i = seed i (reverse ω) by simpa [best,reverse] using this
  refine le_antisymm (hd.le_seed B) (ciSup_le fun A => ?_)
  obtain ⟨v,p,e⟩ := best_attained (reverse ω (A ∪ B)) i
  apply (best_mono (hr.sublist (Finset.subset_union_left (s₂ := B))) i).trans
  rw [e,← hr B (A ∪ B) Finset.subset_union_right]
  exact (p.localize fun _ hy =>
    hb (mem_window.mpr ((mem_window.mp hy).trans (p.le_depth.trans (hn _))))).le_best

section

variable (h : Regular w) (hd : ∀ n : ℕ, ∀ i : ℤ, FiniteDepth (reverse (w n)) i)

include h hd

theorem stabilizes (T : ℝ) (i : ℤ) :
    ∃ n : ℕ, ∀ t ≤ T, ∀ B : Box, window i n ⊆ B →
      evolve (1 : ℕ) (fun _ => 0) (w t B) i = height i (w t) ∧
      evolve (1 : ℕ) (fun _ => 0) (left w t B) i = height i (left w t) := by
  obtain ⟨N,hN⟩ := exists_nat_gt T
  obtain ⟨n,hn⟩ := hd N i
  refine ⟨n,fun t ht B hb => ?_⟩
  have hs (A : Box) : depth (reverse (w t) A) i ≤ n :=
    (depth_mono (h.prefix (ht.trans hN.le) A).sublist.reverse i).trans (hn A)
  exact ⟨local_height (h.consistent t) hs hb,local_height (consistent_left h t)
    (fun A => (depth_mono (left_prefix w t A).sublist.reverse i).trans (hs A)) hb⟩

theorem monotone_height (i : ℤ) : Monotone (fun t => height i (w t)) := by
  intro s t hst
  change height i (w s) ≤ height i (w t)
  obtain ⟨n,hn⟩ := stabilizes h hd t i
  rw [← (hn s hst _ (Finset.Subset.refl _)).1,← (hn t le_rfl _ (Finset.Subset.refl _)).1]
  simpa [best] using best_mono (h.prefix hst (window i n)).sublist.reverse i

theorem right_height (t : ℝ) (i : ℤ) : ∀ᶠ u in 𝓝[>] t, height i (w u) = height i (w t) := by
  obtain ⟨n,hn⟩ := stabilizes h hd (t+1) i
  have ht : t < t+1 := lt_add_one t
  filter_upwards [h.right t (window i n),
    (eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds] with u hu hut
  rw [← (hn u hut.le _ (Finset.Subset.refl _)).1,hu]
  exact (hn t ht.le _ (Finset.Subset.refl _)).1

theorem left_height (t : ℝ) (i : ℤ) :
    ∀ᶠ u in 𝓝[<] t, height i (w u) = height i (left w t) := by
  obtain ⟨n,hn⟩ := stabilizes h hd t i
  filter_upwards [left_limit h t (window i n),self_mem_nhdsWithin] with u hu hut
  rw [← (hn u (le_of_lt hut) _ (Finset.Subset.refl _)).1,hu]
  exact (hn t le_rfl _ (Finset.Subset.refl _)).2

theorem update (hs : Simple w) (t : ℝ) (i : ℤ) :
    height i (w t) = if (left w t {i}).length < (w t {i}).length then
      max (max (height (i-1) (left w t)) (height i (left w t) + 1)) (height (i+1) (left w t))
      else height i (left w t) := by
  rcases step h hs t with he|⟨j,hj⟩
  · simp [he]
  obtain ⟨n,hn⟩ := stabilizes h hd t i
  obtain ⟨a,ha⟩ := stabilizes h hd t (i-1)
  obtain ⟨b,hb⟩ := stabilizes h hd t (i+1)
  let B := insert j (window i n ∪ (window (i-1) a ∪ window (i+1) b))
  have hc := hn t le_rfl B (fun k hk => by simp [B,hk])
  have hl := (ha t le_rfl B (fun k hk => by simp [B,hk])).2
  have hr := (hb t le_rfl B (fun k hk => by simp [B,hk])).2
  rw [← hc.1,hj B,ite_eq_left (show j ∈ B from Finset.mem_insert_self _ _),evolve_last,deposit,
    hl,hc.2,hr,hj {i}]
  by_cases e : j = i <;> simp [e]

end

theorem dynamics (h : Regular w) (hs : Simple w)
    (hd : ∀ n : ℕ, ∀ i : ℤ, FiniteDepth (reverse (w n)) i) : Dynamics w :=
  ⟨left_limit h,consistent_left h,step h hs,unique h hs,stabilizes h hd,
    monotone_height h hd,right_height h hd,left_height h hd,update h hd hs⟩

end KPZ.ClockPath
