module

public import KPZ.ObservedPaths.Testing

@[expose] public section

namespace KPZ.ObservedPaths

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Intervals Response Response.Exposure Response.Meeting

variable {x y z i j k : ℤ} {a b : Move} {w u p q : List Move} {r s : History}
  {B : Box} {ω : Slice} {t N : ℝ≥0} {ξ : Timeline} {n : ℕ}

variable {G F : Finset (Cut N)} {L : (G → ℤ) → ℕ → Prop}
  {H : Set (Observation N)} {D : Observation N → (G → ℤ) → ℕ → Prop}

abbrev Goals (G : Finset (Cut N)) := Finset ((G → ℤ) × ℕ)

def hits (U : Goals G) (z : G → ℤ) (k : ℕ) := ∃ l, (z,l) ∈ U ∧ l ≤ k

theorem monotone_hits (U : Goals G) (z : G → ℤ) : Monotone (hits U z) := by
  rintro _ _ hab ⟨l,hl,hk⟩
  exact ⟨l,hl,hk.trans hab⟩

open scoped Classical in
def allowed (D : Observation N → (G → ℤ) → ℕ → Prop) (S : Goals G)
    (a : Observation N) := S.filter (fun c => D a c.1 c.2)

theorem measurable_allowed (hD : ∀ z k, MeasurableSet {a | D a z k}) (S U : Goals G) :
    MeasurableSet {a | allowed D S a = U} := by
  classical
  simp only [allowed,Finset.ext_iff,Finset.mem_filter,Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro c
  refine MeasurableSet.iff ?_ (MeasurableSet.const _)
  rw [Set.ofPred_and]
  exact (MeasurableSet.const _).inter (hD _ _)

theorem accepted (hm : ∀ a z, Monotone (D a z)) {S : Goals G} {a : Observation N}
    {z : G → ℤ} {k : ℕ} (h : hits (allowed D S a) z k) : D a z k := by
  classical
  obtain ⟨l,hl,hk⟩ := h
  exact hm _ _ hk (Finset.mem_filter.mp hl).2

theorem ordinary_accepted (hm : ∀ a z, Monotone (D a z)) {S : Goals G} {a : Observation N}
    (h : Ordinary G (hits (allowed D S a)) ξ) : Ordinary G (D a) ξ := by
  obtain ⟨y,u,hu,f,hf,hl⟩ := h
  exact ⟨y,u,hu,f,hf,accepted hm hl⟩

theorem monotone_avoiding (J : Prices) (D : Observation N → (G → ℤ) → ℕ → Prop)
    (H : Set (Observation N)) :
    Monotone (fun S : Goals G =>
      {ξ | Avoiding J G (hits (allowed D S (record J N ξ))) ξ ∧ record J N ξ ∈ H}) := by
  classical
  rintro S T hst ξ ⟨⟨x,w,y,u,hw,⟨hu,f,hf,l,hl,hk⟩,ha⟩,hh⟩
  exact ⟨⟨x,w,y,u,hw,⟨hu,f,hf,l,Finset.filter_subset_filter _ hst hl,hk⟩,ha⟩,hh⟩

theorem covers (J : Prices) (D : Observation N → (G → ℤ) → ℕ → Prop) (H : Set (Observation N)) :
    {ξ | Avoiding J G (D (record J N ξ)) ξ ∧ record J N ξ ∈ H} ⊆
      ⋃ S : Goals G, {ξ | Avoiding J G (hits (allowed D S (record J N ξ))) ξ ∧
        record J N ξ ∈ H} := by
  classical
  rintro ξ ⟨⟨x,w,y,u,hw,⟨hu,f,hf,hk⟩,ha⟩,hh⟩
  exact Set.mem_iUnion.mpr ⟨{(fun i => endpoint y (f i),score u)},
    ⟨x,w,y,u,hw,⟨hu,f,hf,score u,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hk⟩,
      le_rfl⟩,ha⟩,hh⟩

end
end KPZ.ObservedPaths
