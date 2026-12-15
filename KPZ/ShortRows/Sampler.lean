module

public import KPZ.Response.AdditionTest

@[expose] public section

namespace KPZ.ShortRows

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Response Response.Coordinates

structure Operation (C : ℝ) where
  region : Set Tile
  event : Set Input
  add : Addition region event
  density : (law.prod noiseLaw).map add.act ≤ ENNReal.ofReal C • law

variable {C : ℝ} {J : Type} {ops : J → Operation C} {s : Finset J}

/-- Each draw supplies the prospective addition at every entry and the
result of executing any specified subset on fresh independent noises. -/
structure Sampler (ops : J → Operation C) (s : Finset J) where
  X : Type
  [meas : MeasurableSpace X]
  μ : Measure X
  [prob : IsProbabilityMeasure μ]
  draw : J → X → Noise
  marginal : ∀ j ∈ s, MeasurePreserving (draw j) μ noiseLaw
  apply : Finset J → Input × X → Input
  measurable : ∀ I, Measurable (apply I)
  density : ∀ I, (law.prod μ).map (apply I) ≤ ENNReal.ofReal (C^s.card) • law
  support : ∀ I y t q, (∀ j ∈ s, j ∈ I → q ∉ (ops j).region) → y q = apply I (y,t) q
  reads : ∀ T, (∀ j ∈ s, (ops j).region ⊆ T) →
    ∀ I ⦃y z⦄, Set.EqOn y z T → ∀ t, Set.EqOn (apply I (y,t)) (apply I (z,t)) T
  selected : ∀ I y t j, j ∈ s → j ∈ I →
    (∀ k ∈ s, k ∈ I → j ≠ k → Disjoint (ops j).region (ops k).region) →
    Set.EqOn (apply I (y,t)) ((ops j).add.act (y,draw j t)) (ops j).region

attribute [instance] Sampler.meas Sampler.prob

namespace Sampler

variable (a : Sampler ops s)

theorem increase {α : Type} [MeasurableSpace α] {m : Measure α} {c d : ℝ} (h : c ≤ d) :
    ENNReal.ofReal c • m ≤ ENNReal.ofReal d • m :=
  Measure.le_iff'.mpr fun _ => mul_le_mul_left (ENNReal.ofReal_le_ofReal h) _

def empty (ops : J → Operation C) : Sampler ops ∅ where
  X := Unit
  μ := Measure.dirac ()
  draw _ _ := Classical.arbitrary _
  marginal := by simp
  apply _ := Prod.fst
  measurable _ := measurable_fst
  density _ := by
    rw [measurePreserving_fst.map_eq]
    simp
  support _ _ _ _ _ := rfl
  reads _ _ _ _ _ h _ := h
  selected := by simp

variable [DecidableEq J]

def step (j : J) (I : Finset J) (p : Input × (a.X × Noise)) :=
  if j ∈ I then (ops j).add.act (a.apply I (p.1,p.2.1),p.2.2)
  else a.apply I (p.1,p.2.1)

theorem step_measurable (j : J) (I : Finset J) : Measurable (a.step j I) := by
  have h : Measurable (fun x : Input × a.X × Noise => a.apply I (x.1,x.2.1)) :=
    (a.measurable I).comp (measurable_fst.prodMk measurable_snd.fst)
  unfold step
  by_cases hj : j ∈ I
  · simp only [ite_eq_left hj]
    exact (ops j).add.measurable.comp (h.prodMk measurable_snd.snd)
  · simp only [ite_eq_right hj]
    exact h

theorem step_density (hc : 1 ≤ C) {j : J} (hj : j ∉ s) (I : Finset J) :
    (law.prod (a.μ.prod noiseLaw)).map (a.step j I) ≤
      ENNReal.ofReal (C^(insert j s).card) • law := by
  rw [Finset.card_insert_of_notMem hj,pow_succ]
  have he := MeasurePreserving.symm _ (measurePreserving_prodAssoc law a.μ noiseLaw)
  have hn := zero_le_one.trans hc
  by_cases h : j ∈ I
  · have hh := Measure.prod_mono (a.density I) (le_refl noiseLaw)
    rw [Measure.prod_smul_left] at hh
    have hstep : a.step j I =
        (ops j).add.act ∘ Prod.map (a.apply I) id ∘ MeasurableEquiv.prodAssoc.symm := by
      funext x; simp only [step,ite_eq_left h]; rfl
    have hp := Measure.map_prod_map (law.prod a.μ) noiseLaw (a.measurable I) measurable_id
    rw [Measure.map_id] at hp
    have hm := (a.measurable I).prodMap (@measurable_id Noise _)
    rw [hstep,← Measure.map_map (ops j).add.measurable (hm.comp he.measurable),
      ← Measure.map_map hm he.measurable,he.map_eq,← hp]
    refine (Measure.map_mono hh (ops j).add.measurable).trans ?_
    rw [Measure.map_smul _ (ops j).add.measurable.aemeasurable,
      ENNReal.ofReal_mul (pow_nonneg hn _),← smul_smul]
    exact Measure.le_iff'.mpr fun _ => mul_le_mul_right ((ops j).density _) _
  · have hp := measurePreserving_fst.comp he
    have hh : a.step j I = a.apply I ∘ (Prod.fst ∘ MeasurableEquiv.prodAssoc.symm) := by
      funext x; simp only [step,ite_eq_right h]; rfl
    rw [hh,← Measure.map_map (a.measurable I) hp.measurable,hp.map_eq]
    exact (a.density I).trans (increase (le_mul_of_one_le_right (pow_nonneg hn _) hc))

def extend (hc : 1 ≤ C) (j : J) (hj : j ∉ s) : Sampler ops (insert j s) where
  X := a.X × Noise
  μ := a.μ.prod noiseLaw
  draw i x := if i = j then x.2 else a.draw i x.1
  marginal := by
    intro i hi
    by_cases h : i = j
    · simp only [ite_eq_left h]
      exact measurePreserving_snd
    · simp only [ite_eq_right h]
      exact (a.marginal i ((Finset.mem_insert.mp hi).resolve_left h)).comp measurePreserving_fst
  apply := a.step j
  measurable := a.step_measurable j
  density := a.step_density hc hj
  support := by
    intro I y t q h
    have he := a.support I y t.1 q fun k hk => h k (Finset.mem_insert_of_mem hk)
    by_cases hi : j ∈ I
    · simp only [step,ite_eq_left hi]
      exact he.trans ((ops j).add.support _ _ (h j (Finset.mem_insert_self _ _) hi))
    · simp only [step,ite_eq_right hi]
      exact he
  reads := by
    intro T h I y z h' t
    have he := a.reads T (fun k hk => h k (Finset.mem_insert_of_mem hk)) I h' t.1
    by_cases hi : j ∈ I
    · simp only [step,ite_eq_left hi]
      exact (ops j).add.reads_on (h j (Finset.mem_insert_self _ _)) he t.2
    · simp only [step,ite_eq_right hi]
      exact he
  selected := by
    intro I y t k hk hi h
    by_cases he : k = j
    · subst k
      simp only [step,ite_eq_left hi,↓reduceIte]
      apply (ops j).add.reads
      intro q hq
      exact (a.support I y t.1 q fun i hs hI =>
        Set.disjoint_left.mp (h i (Finset.mem_insert_of_mem hs) hI
          (fun e => hj (e.symm ▸ hs))) hq).symm
    · have ht := a.selected I y t.1 k ((Finset.mem_insert.mp hk).resolve_left he) hi
        fun i hs => h i (Finset.mem_insert_of_mem hs)
      by_cases hI : j ∈ I
      · simp only [step,ite_eq_left hI,ite_eq_right he]
        intro q hq
        have hn := Set.disjoint_left.mp (h j (Finset.mem_insert_self _ _) hI he) hq
        exact ((ops j).add.support _ _ hn).symm.trans (ht hq)
      · simp only [step,ite_eq_right hI,ite_eq_right he]
        exact ht

theorem exists_sampler (hc : 1 ≤ C) (ops : J → Operation C) (s : Finset J) :
    Nonempty (Sampler ops s) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨empty ops⟩
  | @insert i s hs ih => exact ⟨ih.some.extend hc i hs⟩

end Sampler

end
end KPZ.ShortRows
