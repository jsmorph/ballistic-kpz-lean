module

public import KPZ.ReferenceSpatial.Approx

@[expose] public section

namespace KPZ.ReferenceSpatial

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability Reference Set

variable {i j k l : ℤ} {n m r s t : ℕ} {a b c d p q u v x y h A B C D K M R : ℝ}
  {z z' : Environment}
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Spatial Comparison.Endpoint
variable {Q : FieldLaw} {τ : Time} {γ : ProbabilityMeasure Realization} {κ : ℕ → ℕ} {ι : Type} [Fintype ι]
variable {lft rgt : ι → ℝ} {L ε δ : ℝ}

theorem transfer (hc : Coupled Q τ γ κ) (hL : 0 < L) (hδ : 0 ≤ δ)
    (hm : ∀ᶠ n in atTop, ∃ P : ProbabilityMeasure (Ensemble ι),
      Joint γ P ∧ Except (P : Measure (Ensemble ι)) δ (Match lft rgt L τ n)) :
    ∃ P : ProbabilityMeasure (Family ι),
      MeasurePreserving Prod.fst (P : Measure (Family ι)) Q ∧
      MeasurePreserving Prod.snd (P : Measure (Family ι))
        (Measure.pi fun _ => (Q : Measure Passage)) ∧
      Except (P : Measure (Family ι)) δ (Agree lft rgt L τ) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hc.diverges.eventually hm)
  choose P h₁ h₂ using fun n : ℕ => hN (n+N) (Nat.le_add_left _ _)
  let S := ProbabilityMeasure.pi fun _ : ι => Q
  obtain ⟨Z,k,hk,hZ,hf,hg⟩ := joint_subsequence
    (P := fun n => (P n).map project) (Q := fun _ => Q) (S := fun _ => S)
    tendsto_const_nhds tendsto_const_nhds
    (fun n => (h₁ n).first hc) (fun n => (h₁ n).second hc)
  refine ⟨Z,hf,hg,?_⟩
  have hi : Except (Z : Measure (Family ι)) δ
      (fun v => ∀ r : Read lft rgt L, r.agrees τ v) := by
    refine closed_family (G := fun r : Read lft rgt L => r.agrees τ) hZ hδ
      (fun r => r.closed τ) ?_
    intro s ε he
    have ht := (tendsto_add_atTop_nat N).comp hk.tendsto_atTop
    filter_upwards [ht.eventually (finite_reads (δ := δ) hc s he)] with n hn
    exact hn _ (h₁ _) (h₂ _)
  exact hi.imp fun _ he => agree_reads hL he

end
end KPZ.ReferenceSpatial
