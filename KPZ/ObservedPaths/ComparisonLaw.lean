module

public import KPZ.ObservedPaths.Goals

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

theorem finite_goals (J : Prices) (hH : MeasurableSet H)
    (hD : ∀ z k, MeasurableSet {a | D a z k}) (hm : ∀ a z, Monotone (D a z)) (S : Goals G) :
    process {ξ | Avoiding J G (hits (allowed D S (record J N ξ))) ξ ∧ record J N ξ ∈ H} ≤
      process.prod process {p | Ordinary G (D (record J N p.1)) p.2 ∧ record J N p.1 ∈ H} := by
  let Q (U : Goals G) := H ∩ {a | allowed D S a = U}
  have hQ (U : Goals G) : MeasurableSet (Q U) := hH.inter (measurable_allowed hD S U)
  let E (U : Goals G) := {ξ | Avoiding J G (hits U) ξ ∧ record J N ξ ∈ Q U}
  let F (U : Goals G) := (record J N ⁻¹' Q U) ×ˢ {ξ | Ordinary G (hits U) ξ}
  have hF (U : Goals G) : MeasurableSet (F U) :=
    ((measurable_record J N) (hQ U)).prod
      (measurable_ordinary (D := fun _ => hits U) measurable_id fun _ _ => MeasurableSet.const _)
  have hd : Pairwise (Function.onFun Disjoint F) := by
    intro U V huv
    apply Set.disjoint_left.mpr
    rintro p ⟨⟨_,hu⟩,_⟩ ⟨⟨_,hv⟩,_⟩
    exact huv (hu.symm.trans hv)
  have hl : (⋃ U, F U) ⊆
      {p | Ordinary G (D (record J N p.1)) p.2 ∧ record J N p.1 ∈ H} := by
    apply Set.iUnion_subset
    rintro U p ⟨⟨hh,he⟩,hp⟩
    change allowed D S (record J N p.1) = U at he
    subst U
    exact ⟨ordinary_accepted hm hp,hh⟩
  apply le_trans _ (measure_mono hl)
  rw [measure_iUnion hd hF]
  apply le_trans _ (tsum_le_tsum (f := fun U => process (E U)) ?_)
  · apply le_trans _ (measure_iUnion_le E)
    apply measure_mono
    rintro ξ ⟨hξ,hh⟩
    exact Set.mem_iUnion.mpr ⟨_,hξ,hh,rfl⟩
  intro U
  dsimp only [F]
  rw [Measure.prod_prod,mul_comm]
  exact testing J (hQ U) (monotone_hits U)

/-- The observed optimizer and the fresh-clock comparison.  The second copy of
the process supplies independent clocks with the observed prescription held fixed. -/
theorem comparison (J : Prices) (hH : MeasurableSet H)
    (hD : ∀ z k, MeasurableSet {a | D a z k}) (hm : ∀ a z, Monotone (D a z)) :
    process {ξ | Avoiding J G (D (record J N ξ)) ξ ∧ record J N ξ ∈ H} ≤
      process.prod process {p | Ordinary G (D (record J N p.1)) p.2 ∧ record J N p.1 ∈ H} := by
  apply (measure_mono (covers J D H)).trans
  rw [(monotone_avoiding J D H).measure_iUnion]
  exact iSup_le (finite_goals J hH hD hm)

end
end KPZ.ObservedPaths
