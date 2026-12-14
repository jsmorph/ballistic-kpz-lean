module

public import KPZ.Equilibrium.Profile

@[expose] public section

namespace KPZ.Equilibrium

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

theorem continuous_deposit (i : ℤ) : Continuous fun h : Profile => deposit 1 h i := by
  apply continuous_pi
  intro j
  by_cases hi : i = j <;> simp only [deposit,hi,ite_true,ite_false] <;> fun_prop

theorem continuous_evolve (r : History) : Continuous fun h : Profile => evolve 1 h r := by
  induction r with
  | nil => exact continuous_id
  | cons i r ih => exact ih.comp (continuous_deposit i)

theorem evolve_mono {r s : History} (hr : r.Sublist s) (f : Profile) (x : ℤ) :
    evolve 1 f r.reverse x ≤ evolve 1 f s.reverse x := by
  obtain ⟨w,p,e⟩ := height_attained 1 f r x
  obtain ⟨u,q,eq,h,_⟩ := p.insert hr
  rw [e,← eq]
  apply le_trans _ (q.le_height 1 f)
  simp only [nsmul_one]
  exact add_le_add le_rfl (Int.ofNat_le.mpr h)

theorem evolve_const (f : Profile) (r : History) (c : ℤ) :
    evolve 1 (fun i => f i + c) r = fun i => evolve 1 f r i + c := by
  induction r generalizing f with
  | nil => rfl
  | cons j r ih =>
    have e : deposit 1 (fun i => f i + c) j = fun i => deposit 1 f j i + c := by
      funext i
      simp only [deposit]
      split <;> omega
    change evolve 1 (deposit 1 (fun i => f i + c) j) r = fun i => evolve 1 (deposit 1 f j) r i + c
    rw [e,ih]

theorem evolve_nondec (f : Profile) (r : History) (x : ℤ) : f x ≤ evolve 1 f r x := by
  have h := evolve_mono (List.nil_sublist r.reverse) f x
  rwa [List.reverse_reverse] at h

theorem evolve_hit (f : Profile) (r : History) {x : ℤ} (h : x ∈ r) :
    prospective f x ≤ evolve 1 f r x := by
  have h' := evolve_mono (List.singleton_sublist.mpr (List.mem_reverse.mpr h)) f x
  rw [List.reverse_reverse] at h'
  simpa [evolve,deposit,prospective] using h'

theorem evolve_miss (f : Profile) (r : History) {x : ℤ} (h : x ∉ r) :
    evolve 1 f r x = f x := by
  induction r generalizing f with
  | nil => rfl
  | cons i r ih =>
    simp only [List.mem_cons,not_or] at h
    exact (ih (deposit 1 f i) h.2).trans (by simp [deposit,Ne.symm h.1])

def Regular (ω : Slice) := Consistent (reverse ω) ∧ ∀ x, FiniteDepth (reverse ω) x

theorem regular_ae (t : ℝ≥0) : ∀ᵐ ω ∂clocks t, Regular ω :=
  (reverse_clocks t).quasiMeasurePreserving.ae ((clocks_consistent t).and (finite_depth t))

def flow (f : Profile) (ω : Slice) (x : ℤ) : ℤ := ⨆ B, evolve 1 f (ω B) x

@[fun_prop] theorem measurable_flow : Measurable (fun p : Profile × Slice => flow p.1 p.2) := by
  apply measurable_pi_iff.mpr
  intro x
  apply Measurable.iSup
  intro B
  have h : Measurable (fun p : Profile × History => evolve 1 p.1 p.2) :=
    measurable_from_prod_countable_left fun r => (continuous_evolve r).measurable
  exact (measurable_pi_apply _).comp
    (h.comp (measurable_fst.prodMk ((measurable_pi_apply B).comp measurable_snd)))

theorem stabilizes {ω : Slice} (hω : Regular ω) (x : ℤ) :
    ∀ᶠ B : Box in atTop, ∀ f, evolve 1 f (ω B) x = flow f ω x := by
  obtain ⟨hc,hd⟩ := hω
  obtain ⟨n,hn⟩ := hd x
  filter_upwards [eventually_ge_atTop (window x n)] with B hb
  intro f
  apply Eq.symm
  apply IsGreatest.csSup_eq
  refine ⟨⟨B,rfl⟩,?_⟩
  rintro _ ⟨A,rfl⟩
  have hB := hc B (A ∪ B) Finset.subset_union_right
  have ha := evolve_mono (hc.sublist (Finset.subset_union_left (s₁ := A) (s₂ := B))) f x
  obtain ⟨w,p,e⟩ := height_attained 1 f (reverse ω (A ∪ B)) x
  have hp : Path (reverse ω B) x w := by
    rw [← hB]
    apply p.localize
    intro y hy
    exact hb (mem_window.mpr ((mem_window.mp hy).trans (p.le_depth.trans (hn _))))
  have he' := hp.le_height 1 f
  rw [← e] at he'
  simpa [reverse] using ha.trans he'

theorem evolve_limit {ω : Slice} (hω : Regular ω) (f : Profile) :
    Tendsto (fun B => evolve 1 f (ω B)) atTop (𝓝 (flow f ω)) := by
  apply tendsto_pi_nhds.mpr
  intro x
  exact tendsto_const_nhds.congr' ((stabilizes hω x).mono (fun _ h => (h f).symm))

theorem continuous_flow {ω : Slice} (hω : Regular ω) : Continuous fun f => flow f ω := by
  apply continuous_pi
  intro x
  obtain ⟨B,hB⟩ := (stabilizes hω x).exists
  simp_rw [← hB]
  exact (continuous_apply _).comp (continuous_evolve _)

theorem flow_const {ω : Slice} (hω : Regular ω) (f : Profile) (c : ℤ) :
    flow (fun i => f i + c) ω = fun i => flow f ω i + c := by
  funext i
  obtain ⟨B,hB⟩ := (stabilizes hω i).exists
  rw [← hB,← hB,evolve_const]

theorem flow_nondec {ω : Slice} (hω : Regular ω) (f : Profile) (x : ℤ) :
    f x ≤ flow f ω x := by
  obtain ⟨B,hB⟩ := (stabilizes hω x).exists
  rw [← hB]
  exact evolve_nondec _ _ _

theorem flow_join {ω η : Slice} (hω : Regular ω) (hη : Regular η)
    (hj : Regular (join (ω,η))) (f : Profile) :
    flow f (join (ω,η)) = flow (flow f ω) η := by
  refine tendsto_nhds_unique (evolve_limit hj f) ?_
  apply tendsto_pi_nhds.mpr
  intro x
  have h := (continuous_flow hη).continuousAt.tendsto.comp (evolve_limit hω f)
  apply (tendsto_pi_nhds.mp h x).congr'
  filter_upwards [stabilizes hη x] with B hb
  simp only [Function.comp_apply,join,evolve_append,hb]

end
end KPZ.Equilibrium
