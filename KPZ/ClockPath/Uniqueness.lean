module

public import KPZ.ClockPath.Process

@[expose] public section

namespace KPZ.ClockPath

open Intervals MeasureTheory Filter Topology
noncomputable section

def counts (w : ℝ → Slice) (i : ℤ) (t : ℝ) := (w t {i}).length

structure Follows (N : ℤ → ℝ → ℕ) (f : ℤ → ℝ → ℕ) : Prop where
  initial : ∀ i t, t ≤ 0 → f i t = 0
  right : ∀ i t, ∀ᶠ s in 𝓝[>] t, f i s = f i t
  update : ∀ i t, 0 < t → ∀ᶠ s in 𝓝[<] t, f i t =
    if N i s < N i t then max (max (f (i-1) s) (f i s + 1)) (f (i+1) s) else f i s

variable {w : ℝ → Slice} {i : ℤ} {s t : ℝ} {f g : ℤ → ℝ → ℕ}

theorem follows (h : Regular w) (hd : Dynamics w) :
    Follows (counts w) (fun i t => height i (w t)) := by
  refine ⟨fun i t ht => ?_,fun i t => hd.right t i,fun i t _ => ?_⟩
  · simp [h.zero t ht,height,empty,evolve]
  filter_upwards [hd.left_limit t {i},hd.left_height t (i-1),hd.left_height t i,
    hd.left_height t (i+1)] with s h₁ h₂ h₃ h₄
  simp only [counts,h₁,h₂,h₃,h₄]
  exact hd.update t i

private theorem first_difference {N : ℤ → ℝ → ℕ} (hf : Follows N f) (hg : Follows N g)
    (he : f i t ≠ g i t) :
    ∃ r : ℝ, 0 < r ∧ r ≤ t ∧ f i r ≠ g i r ∧ ∀ s < r, f i s = g i s := by
  let S := {u : ℝ | f i u ≠ g i u}
  have hb : 0 ∈ lowerBounds S := by
    intro u hu
    exact le_of_not_gt fun h => hu ((hf.initial i u h.le).trans (hg.initial i u h.le).symm)
  have hn : S.Nonempty := ⟨t,he⟩
  let r := sInf S
  have hr : f i r ≠ g i r := by
    intro h
    obtain ⟨b,hb',hsub⟩ := (nhdsGT_basis r).mem_iff.mp ((hf.right i r).and (hg.right i r))
    obtain ⟨u,hu,hu'⟩ := exists_lt_of_csInf_lt hn hb'
    have hru : r < u := (csInf_le ⟨0,hb⟩ hu).lt_of_ne (by rintro rfl; exact hu h)
    obtain ⟨ha,hb⟩ := hsub ⟨hru,hu'⟩
    exact hu (ha.trans (h.trans hb.symm))
  refine ⟨r,lt_of_not_ge (fun h => hr ((hf.initial i r h).trans (hg.initial i r h).symm)),
    csInf_le ⟨0,hb⟩ he,hr,fun s hs => ?_⟩
  exact by_contra fun h => hs.not_ge (csInf_le ⟨0,hb⟩ h)

private theorem earlier_difference (hd : Dynamics w)
    (hf : Follows (counts w) f) (hg : Follows (counts w) g) (he : f i t ≠ g i t) :
    ∃ r ≤ t, Rings w r i ∧ ∃ s < r, ∃ j : ℤ, (j = i-1 ∨ j = i+1) ∧ f j s ≠ g j s := by
  obtain ⟨r,hr,hrt,hdiff,hbefore⟩ := first_difference hf hg he
  obtain ⟨s,hs,h₀,h₁,h₂⟩ := ((show ∀ᶠ s in 𝓝[<] r, s < r from self_mem_nhdsWithin).and
    ((hd.left_limit r {i}).and ((hf.update i r hr).and (hg.update i r hr)))).exists
  have h₃ := hbefore s hs
  rw [h₁,h₂] at hdiff
  split at hdiff
  next hh =>
    refine ⟨r,hrt,by simpa only [Rings,counts,h₀] using hh,s,hs,?_⟩
    by_cases hl : f (i-1) s = g (i-1) s
    · exact ⟨i+1,.inr rfl,fun hu => hdiff (by rw [hl,h₃,hu])⟩
    exact ⟨i-1,.inl rfl,hl⟩
  exact (hdiff h₃).elim

private theorem precedes (h : Regular w) (hd : Dynamics w) (hr : Rings w t i)
    (hst : s < t) (B : Box) :
    (i :: reverse (w s) B).Sublist (reverse (w t) (insert i B)) := by
  let A := insert i B
  have ha : w t A = left w t A ++ [i] := by
    rcases hd.step t with he|⟨j,hj⟩
    · simp [Rings,he] at hr
    have hji : j = i := by
      by_contra hn
      simp [Rings,hj,hn] at hr
    subst j
    simpa [A] using hj (insert i B)
  obtain ⟨u,hs,hu,he⟩ := ((show ∀ᶠ u in 𝓝[<] t, s < u from
    (eventually_gt_nhds hst).filter_mono nhdsWithin_le_nhds).and
    ((show ∀ᶠ u in 𝓝[<] t, u < t from self_mem_nhdsWithin).and (hd.left_limit t A))).exists
  have hs' : (w s B).Sublist (w u A) :=
    ((h.consistent s).sublist (Finset.subset_insert i B)).trans (h.prefix hs.le A).sublist
  rw [he] at hs'
  change (i :: (w s B).reverse).Sublist (w t A).reverse
  rw [ha,List.reverse_append,List.reverse_singleton,List.singleton_append]
  exact hs'.reverse.cons_cons i

private theorem disagreement_depth (h : Regular w) (hd : Dynamics w)
    (hf : Follows (counts w) f) (hg : Follows (counts w) g)
    (he : f i t ≠ g i t) (n : ℕ) : ∃ B, n ≤ depth (reverse (w t) B) i := by
  induction n generalizing i t with
  | zero => exact ⟨∅,Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨r,hr,hring,s,hs,j,hj,hne⟩ := earlier_difference hd hf hg he
    obtain ⟨B,hB⟩ := ih hne
    have hsub := (precedes h hd hring hs B).trans
      (h.prefix hr (insert i B)).sublist.reverse
    refine ⟨insert i B,le_trans ?_ (depth_mono hsub i)⟩
    rw [depth,ite_eq_left rfl]
    rcases hj with rfl|rfl <;> omega

theorem unique_solution (h : Regular w) (hd : Dynamics w)
    (hb : ∀ n : ℕ, ∀ i, FiniteDepth (reverse (w n)) i)
    (hf : Follows (counts w) f) (hg : Follows (counts w) g) : f = g := by
  funext i t
  by_contra he
  obtain ⟨N,hN⟩ := exists_nat_gt t
  obtain ⟨n,hn⟩ := hb N i
  obtain ⟨B,hB⟩ := disagreement_depth h hd hf hg he (n+1)
  exact Nat.not_succ_le_self n (hB.trans
    ((depth_mono (h.prefix hN.le B).sublist.reverse i).trans (hn B)))

theorem unique_ae : ∀ᵐ ξ ∂process,
    ∀ f : ℤ → ℝ → ℕ, Follows (counts (fun t => history t ξ)) f ↔ f = fun i t => H i t ξ := by
  filter_upwards [regular_history,dynamics_ae,depth_ae] with ξ hr hd h f
  exact ⟨fun hf => unique_solution hr hd h hf (follows hr hd),
    fun he => he.symm ▸ follows hr hd⟩

end
end KPZ.ClockPath
