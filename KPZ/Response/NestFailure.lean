module

public import KPZ.Response.NestEvidence

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Nest

open Coarse
open scoped ENNReal Classical

open Geometry
open scoped Exposure

def Fault (S : Set ℝ) (p : Sample) (N r : ℝ≥0)
    (i : ℤ) (v : List Move) (j : ℤ) (w : List Move) : Option ℝ → Prop
  | none =>
    ∃ a ∈ S, ∃ b ∈ S, -4*(r:ℝ) ≤ a ∧ (r:ℝ)/16 ≤ b-a ∧ b ≤ 4*(r:ℝ) ∧
    ∃ x f z g, Part p.2 (-p.1.2) a b (N-p.1.2) i v x f ∧
      Part p.2 (-p.1.2) a b (N-p.1.2) j w z g ∧ Apart (read p.2 a b) x f z g
  | some u =>
    ∃ x z, Position p.2 (-p.1.2) i v 0 x ∧ Position p.2 (-p.1.2) j w 0 z ∧
      u/10*spatialWidth r < |(x:ℝ)-z|

def Failed (S : Set ℝ) (N r : ℝ≥0) (D ξ : ℝ) (u : Option ℝ)
    (J : Prizes) (p : Sample) :=
  ∃ i v j w, Near J N p.1 p.2 (ξ*beta r) i v ∧ Near J N p.1 p.2 (ξ*beta r) j w ∧
    Restricted p.2 p.1 N r D (source J p.1 i) v ∧
    Restricted p.2 p.1 N r D (source J p.1 j) w ∧
    Fault S p N r (source J p.1 i) v (source J p.1 j) w u

def faults (S : Set ℝ) (e : Experiment) (N r : ℝ≥0) (D ξ : ℝ) (u : Option ℝ) :=
  {p | Failed S N r D ξ u e.A p ∨ Failed S N r D ξ u e.B p}

theorem obs_bex {S : Set ℝ} (hS : S.Countable) {P : ℝ → Sample → Prop}
    (h : ∀ i ∈ S, Observable (P i)) : Observable (fun p => ∃ i ∈ S, P i p) := by
  have he : {p | ∃ i ∈ S, P i p} = ⋃ i ∈ S, {p | P i p} := by ext; simp
  rw [Observable,he]
  exact MeasurableSet.biUnion hS h

theorem obs_fault {S : Set ℝ} (hS : S.Countable) (N r : ℝ≥0)
    {x z : Sample → ℤ} (hx : Measurable x) (hz : Measurable z) (v w : List Move)
    (u : Option ℝ) :
    Observable (fun p => Fault S p N r (x p) v (z p) w u) := by
  cases u with
  | none =>
    simp only [Fault]
    exact obs_bex hS fun _ _ => obs_bex hS fun _ _ => (obs_const _).and
      ((obs_const _).and ((obs_const _).and
        (obs_ex fun i => obs_ex fun f => obs_ex fun j => obs_ex fun g =>
          (obs_part N measurable_const measurable_const hx v i f).and
          ((obs_part N measurable_const measurable_const hz w j g).and
            (obs_apart measurable_const measurable_const measurable_const measurable_const f g)))))
  | some u =>
    simp only [Fault]
    exact obs_ex fun i => obs_ex fun j => (obs_position hx v i).and
      ((obs_position hz w j).and (obs_const _))

theorem obs_failed {S : Set ℝ} (hS : S.Countable) (N r : ℝ≥0) (D ξ : ℝ)
    (u : Option ℝ) (J : Prizes) : Observable (Failed S N r D ξ u J) :=
  obs_ex fun i => obs_ex fun v => obs_ex fun j => obs_ex fun w =>
    (obs_near J N _ i v).and ((obs_near J N _ j w).and
      ((obs_restricted N r D (source_measurable J i) v).and
        ((obs_restricted N r D (source_measurable J j) w).and
          (obs_fault hS N r (source_measurable J i) (source_measurable J j) v w u))))

theorem faults_measurable {S : Set ℝ} (hS : S.Countable) (e : Experiment)
    (N r : ℝ≥0) (D ξ : ℝ) (u : Option ℝ) : MeasurableSet (faults S e N r D ξ u) :=
  MeasurableSet.union (obs_failed hS N r D ξ u e.A) (obs_failed hS N r D ξ u e.B)

theorem meet {S : Set ℝ} {e : Experiment} {N r : ℝ≥0} {D ξ ξ' u : ℝ}
    {p : Sample} (h₁ : p ∉ faults S e N r D ξ none)
    (h₂ : p ∉ faults S e N r D ξ' (some u)) {J : Prizes} (hJ : J = e.A ∨ J = e.B) :
    Meeting S p.2 p.1 N r D ξ ξ' u J where
  meet := by
    intro i v j w h h' hv hw a ha b hb hl ht hr x f z g hf hg he
    have hh : Failed S N r D ξ none J p :=
      ⟨i,v,j,w,h,h',hv,hw,a,ha,b,hb,hl,ht,hr,x,f,z,g,hf,hg,he⟩
    rcases hJ with rfl|rfl
    · exact h₁ (.inl hh)
    exact h₁ (.inr hh)
  diameter := by
    intro i v j w h h' hv hw x z hx hz
    by_contra! he
    have hh : Failed S N r D ξ' (some u) J p :=
      ⟨i,v,j,w,h,h',hv,hw,x,z,hx,hz,he⟩
    rcases hJ with rfl|rfl
    · exact h₂ (.inl hh)
    exact h₂ (.inr hh)

end Nest

end Coordinates

end Response

end
end KPZ
