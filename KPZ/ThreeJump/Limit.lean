module

public import KPZ.ThreeJump.Theorem
public import KPZ.JointLimit
public import KPZ.Brownian.Unique

@[expose] public section

namespace KPZ.ThreeJump

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Jump
noncomputable section

variable {σ : LineLaw} {ν : FieldLaw} {τ : Time}
  {a b c p q r s x y z u R A B C K : ℝ} {w : Pair}

theorem reference_assumptions {κ : ℕ → ℕ} (hc : ReferenceCompact.Converges κ ν)
    (hκ : StrictMono κ) (hb : Brownian.Law σ 2) :
    Normalized σ ν ∧ Spatial.OutputBound σ ν ∧ Flat.Adjoint σ ν := by
  obtain ⟨hν,hq,ha⟩ := ReferenceCompact.limit hc hκ
  obtain ⟨_,σ',_,_,_,_,hn,hs,_⟩ := Transition.subsequence hν ha tendsto_id
  obtain rfl := hb.unique hn.brownian
  exact ⟨hn,(ReferenceSpatial.kernel ha).output hn.bounds,
    ha.adjoint hb hs hν (Reference.coercivity hν hq)⟩

theorem limit_assumptions {W A : ℝ≥0 → ℝ} (h : JointLimit ν W A) (hb : Brownian.Law σ 2) :
    Normalized σ ν ∧ Spatial.OutputBound σ ν ∧ Flat.Adjoint σ ν :=
  reference_assumptions (κ := id) ⟨tendsto_id,h.reference⟩ strictMono_id hb

theorem lemma_35_1 {W A : ℝ≥0 → ℝ} (h : JointLimit ν W A) (hb : Brownian.Law σ 2)
    (τ : Time) (p q : ℝ) :
    (∫ w, exp ((p-q)/2 * gain τ (kink p q 0) 0 w) ∂(σ.prod ν : Measure Pair)) =
      exp (τ.val / 24 * (p^3 - q^3)) := by
  obtain ⟨hn,hs,ha⟩ := limit_assumptions h hb
  exact jump hn hs ha τ p q

end
end KPZ.ThreeJump
