module

public import KPZ.Exchange.Theorem
public import KPZ.ExchangeLimit.Endpoints
public import KPZ.JointLaw.Theorem
public import KPZ.Reconstruction.Theorem
public import KPZ.Transition.Deposition

public section

namespace KPZ.Landscape

open MeasureTheory ProbabilityTheory Filter Topology
open Profiles Intrinsic Geodesics Drift KPZDirectedLandscape

variable {σ : LineLaw} {P Q : FieldLaw}

theorem equal (hp : Normalized σ P) (hq : Normalized σ Q) (hs : Flat.Growth σ)
    (ha : Reference.Approximation Q) (he : ∀ τ, Transition.Agreement σ P Q τ) : P = Q :=
  Reconstruction.equal hp hq hs <| ExchangeLimit.agreement hp hq
    fun _ _ _ p y =>
      Exchange.interior hp hq hs he (JointLaw.branch_bound hq hp hs ha) p y (add_comm _ _)

theorem deposition (hQ : Laws.Limit Q) (ha : Reference.Approximation Q) :
    Tendsto PointSource.deposition atTop (𝓝 Q) := by
  apply tendsto_of_subseq_tendsto
  intro k hk
  obtain ⟨φ,σ,P,_,ht,hp,hq,hs,he⟩ := Transition.subsequence hQ ha hk
  rw [equal hp hq hs ha he] at ht
  exact ⟨φ,ht⟩

theorem unique (hP : Laws.Limit P) (ha : Reference.Approximation P)
    (hQ : Laws.Limit Q) (hb : Reference.Approximation Q) : P = Q :=
  tendsto_nhds_unique (deposition hP ha) (deposition hQ hb)

end KPZ.Landscape
