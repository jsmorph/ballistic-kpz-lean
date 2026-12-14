module

public import KPZ.Equilibrium.Dynamics

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Equilibrium

abbrev Heights := ℤ → ℝ

/-- The deposition flow with real initial heights, before subtracting the mean drift. -/
def evolution (f : Heights) (ω : Slice) (i : ℤ) : ℝ := ⨆ B, evolve 1 f (ω B) i

@[fun_prop] theorem continuous_evolve_real (r : History) :
    Continuous (fun f : Heights => evolve 1 f r) := by
  induction r with
  | nil => exact continuous_id
  | cons i r ih =>
    apply ih.comp (f := fun f : Heights => deposit 1 f i)
    apply continuous_pi
    intro j
    unfold deposit
    split <;> fun_prop

@[fun_prop] theorem measurable_evolution :
    Measurable (fun p : Heights × Slice => evolution p.1 p.2) := by
  apply measurable_pi_iff.mpr
  intro x
  apply Measurable.iSup
  intro B
  have h : Measurable (fun p : Heights × History => evolve 1 p.1 p.2) :=
    measurable_from_prod_countable_left fun r => (continuous_evolve_real r).measurable
  exact (measurable_pi_apply _).comp
    (h.comp (measurable_fst.prodMk ((measurable_pi_apply B).comp measurable_snd)))

variable {ω η : Slice} {i : ℤ} {A B : Box} {n : ℕ} {w : List Move}

private theorem path_le_box (f : Heights) (hc : Consistent (reverse ω))
    (hn : ∀ A, depth (reverse ω A) i ≤ n) (hb : window i n ⊆ B)
    (hp : Path (reverse ω A) i w) :
    f (endpoint i w) + score w ≤ evolve 1 f (ω B) i := by
  obtain ⟨q,p,e,hs,_⟩ := hp.insert
    (hc.sublist (Finset.subset_union_left (s₁ := A) (s₂ := B)))
  have hq : Path (reverse ω B) i q := by
    rw [← hc B (A ∪ B) Finset.subset_union_right]
    apply p.localize
    intro j hj
    exact hb (mem_window.mpr ((mem_window.mp hj).trans (p.le_depth.trans (hn _))))
  rw [← e]
  apply le_trans (add_le_add_right (Nat.cast_le.mpr hs) _)
  simpa only [reverse,List.reverse_reverse,nsmul_one] using hq.le_height 1 f

theorem evolution_box (f : Heights) (hc : Consistent (reverse ω))
    (hn : ∀ A, depth (reverse ω A) i ≤ n) (hb : window i n ⊆ B) :
    evolution f ω i = evolve 1 f (ω B) i := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨B,rfl⟩,?_⟩
  rintro _ ⟨A,rfl⟩
  obtain ⟨w,p,e⟩ := height_attained 1 f (reverse ω A) i
  simp only [reverse,List.reverse_reverse,nsmul_one] at e
  exact e.le.trans (path_le_box f hc hn hb p)

theorem evolution_stabilizes (hω : Regular ω) (i : ℤ) :
    ∀ᶠ B : Box in atTop, ∀ f : Heights, evolve 1 f (ω B) i = evolution f ω i := by
  obtain ⟨n,hn⟩ := hω.2 i
  filter_upwards [eventually_ge_atTop (window i n)] with B hb
  exact fun f => (evolution_box f hω.1 hn hb).symm

theorem path_le_evolution (f : Heights) (hω : Regular ω) (hp : Path (reverse ω A) i w) :
    f (endpoint i w) + score w ≤ evolution f ω i := by
  obtain ⟨n,hn⟩ := hω.2 i
  rw [evolution_box f hω.1 hn (Finset.Subset.refl _)]
  exact path_le_box f hω.1 hn (Finset.Subset.refl _) hp

theorem evolution_attained (f : Heights) (hω : Regular ω) (i : ℤ) :
    ∃ B w, Path (reverse ω B) i w ∧ evolution f ω i = f (endpoint i w) + score w := by
  obtain ⟨B,hB⟩ := (evolution_stabilizes hω i).exists
  obtain ⟨w,p,e⟩ := height_attained 1 f (reverse ω B) i
  refine ⟨B,w,p,?_⟩
  rw [← hB]
  simpa only [reverse,List.reverse_reverse,nsmul_one] using e

theorem evolution_ge (f : Heights) (hω : Regular ω) (i : ℤ) : f i ≤ evolution f ω i := by
  have p : Path (reverse ω ∅) i [] := by
    have he : reverse ω ∅ = [] := by
      rw [← hω.1 ∅ ∅ (Finset.Subset.refl _)]
      simp [restrict]
    rw [he]
    exact .nil _
  simpa [endpoint,score] using path_le_evolution f hω p

theorem evolution_limit (f : Heights) (hω : Regular ω) :
    Tendsto (fun B => evolve 1 f (ω B)) atTop (𝓝 (evolution f ω)) := by
  apply tendsto_pi_nhds.mpr
  exact fun i => tendsto_const_nhds.congr' ((evolution_stabilizes hω i).mono
    fun _ h => (h f).symm)

theorem continuous_evolution (hω : Regular ω) : Continuous fun f => evolution f ω := by
  apply continuous_pi
  intro i
  obtain ⟨B,hB⟩ := (evolution_stabilizes hω i).exists
  simp_rw [← hB]
  exact (continuous_apply _).comp (continuous_evolve_real _)

theorem evolution_join (f : Heights) (hω : Regular ω) (hη : Regular η)
    (hj : Regular (join (ω,η))) :
    evolution f (join (ω,η)) = evolution (evolution f ω) η := by
  refine tendsto_nhds_unique (evolution_limit f hj) ?_
  apply tendsto_pi_nhds.mpr
  intro i
  have h := (continuous_evolution hη).continuousAt.tendsto.comp (evolution_limit f hω)
  apply (tendsto_pi_nhds.mp h i).congr'
  filter_upwards [evolution_stabilizes hη i] with B hb
  simp only [Function.comp_apply,join,evolve_append,hb]

theorem evolution_add (f : Heights) (hω : Regular ω) (c : ℝ) :
    evolution (fun i => f i + c) ω = fun i => evolution f ω i + c := by
  funext i
  obtain ⟨A,w,p,e⟩ := evolution_attained f hω i
  obtain ⟨B,q,r,h⟩ := evolution_attained (fun i => f i + c) hω i
  have hu := path_le_evolution f hω r
  have hl := path_le_evolution (fun i => f i + c) hω p
  linarith

theorem evolution_cast (f : Profile) (hω : Regular ω) :
    evolution (fun i => (f i : ℝ)) ω = fun i => (flow f ω i : ℝ) := by
  funext i
  obtain ⟨B,hB,hB'⟩ := ((evolution_stabilizes hω i).and (stabilizes hω i)).exists
  rw [← hB,← hB']
  obtain ⟨w,p,e⟩ := height_attained (1 : ℝ) (fun i => (f i : ℝ)) (reverse ω B) i
  obtain ⟨u,q,d⟩ := height_attained (1 : ℤ) f (reverse ω B) i
  have hu := p.le_height 1 f
  have hl := q.le_height (1 : ℝ) (fun i => (f i : ℝ))
  simp only [reverse,List.reverse_reverse,nsmul_one] at e d hu hl
  rw [e,d]
  push_cast
  exact le_antisymm (by rw [d] at hu; exact_mod_cast hu) (by rwa [← e])

end Response

end
end KPZ
