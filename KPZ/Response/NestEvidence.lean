module

public import KPZ.Response.NestObserved
public import KPZ.Response.MeetingInput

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

theorem obs_maximal (N : ℝ≥0) (J : Prizes) (L : ℝ) :
    Observable (fun p => Maximal J N p.1 p.2 L) := by
  have he (p : Sample) : Maximal J N p.1 p.2 L ↔
      (∀ i w, i ∈ J.indices → Segment (read p.2 (-p.1.2) (N-p.1.2)) (source J p.1 i) w →
        Geometry.total J N p.1 i w ≤ Geometry.value J N p.1 p.2) ∧
      (∃ i w, Near J N p.1 p.2 0 i w) ∧
      (∀ i u j k v, i ∈ J.indices → Segment (read p.2 (-p.1.2) 0) (source J p.1 i) u →
        Allowed 0 (endpoint (source J p.1 i) u) j k →
        Segment (read p.2 0 (N-p.1.2)) j v →
        J.reward i + Band.earned (-p.1.2) 0 u + k + Band.earned 0 (N-p.1.2) v ≤
          Geometry.value J N p.1 p.2 + L) :=
    ⟨fun h => ⟨@h.upper,h.attained,@h.option⟩,fun h => ⟨h.1,h.2.1,h.2.2⟩⟩
  simp_rw [he]
  refine Observable.and (obs_all fun i => obs_all fun w => (obs_const _).imp
    ((obs_segment measurable_fst.snd.neg (measurable_const.sub measurable_fst.snd)
      (source_measurable J i) w).imp ?_)) ?_
  · exact measurableSet_le (total_measurable J N i w) (value_measurable J N)
  refine Observable.and (obs_ex fun i => obs_ex fun w => obs_near J N 0 i w) ?_
  refine obs_all fun i => obs_all fun u => obs_all fun j => obs_all fun k => obs_all fun v =>
    (obs_const _).imp ((obs_segment measurable_fst.snd.neg measurable_const
      (source_measurable J i) u).imp (Observable.imp ?_
      ((obs_segment measurable_const (measurable_const.sub measurable_fst.snd)
        measurable_const v).imp ?_)))
  · exact obs_countable (end_measurable (source_measurable J i) u)
      (P := fun _ x => Allowed 0 x j k) (fun _ => obs_const _)
  exact measurableSet_le (by unfold Band.earned; fun_prop) ((value_measurable J N).add
    measurable_const)

def exhibits (N : ℝ≥0) (J : Prizes) (L : ℝ) (z i : ℤ) (u v : List Move) (p : Sample) :=
  Segment (read p.2 (-p.1.2) 0) (source J p.1 i) u ∧
  Segment (read p.2 0 (N-p.1.2)) z v ∧ endpoint (source J p.1 i) u = z ∧
  Near J N p.1 p.2 L i (u++v)

theorem obs_exhibits (N : ℝ≥0) (J : Prizes) (L : ℝ) (z i : ℤ) (u v : List Move) :
    Observable (exhibits N J L z i u v) :=
  (obs_segment measurable_fst.snd.neg measurable_const (source_measurable J i) u).and
    ((obs_segment measurable_const (measurable_const.sub measurable_fst.snd)
      measurable_const v).and ((obs_eq (end_measurable (source_measurable J i) u)
        measurable_const).and (obs_near _ _ _ _ _)))

theorem obs_witnesses (e : Experiment) (N : ℝ≥0) (L : ℝ) :
    Observable (fun p => Witnesses e N p.1 p.2 L) := by
  have he (p : Sample) : Witnesses e N p.1 p.2 L ↔
      ∃ i u v j w f, exhibits N e.A L 0 i u v p ∧ exhibits N e.B L 1 j w f p ∧
        Apart (read p.2 (-p.1.2) 0) (source e.A p.1 i) u (source e.B p.1 j) w := by
    constructor
    · rintro ⟨a,b,h⟩
      exact ⟨_,_,_,_,_,_,⟨a.first,a.last,a.finish,a.near⟩,
        ⟨b.first,b.last,b.finish,b.near⟩,h⟩
    rintro ⟨i,u,v,j,w,f,⟨h₁,h₂,h₃,h₄⟩,⟨h₅,h₆,h₇,h₈⟩,h⟩
    exact ⟨⟨i,u,v,h₁,h₂,h₃,h₄⟩,⟨j,w,f,h₅,h₆,h₇,h₈⟩,h⟩
  simp_rw [he]
  exact obs_ex fun i => obs_ex fun u => obs_ex fun v => obs_ex fun j => obs_ex fun w =>
    obs_ex fun f => (obs_exhibits _ _ _ _ i u v).and ((obs_exhibits _ _ _ _ j w f).and
      (obs_apart measurable_fst.snd.neg measurable_const
        (source_measurable _ _) (source_measurable _ _) _ _))

structure Evidence (e : Experiment) (n N : ℝ≥0) (ρ L : ℝ) (p : Sample) : Prop where
  start : (n:ℝ)^(1-ρ/8) ≤ p.1.2
  stop : p.1.2 ≤ (N:ℝ)/2
  site : p.1.1 ∈ Truncation.sites n
  witnesses : Witnesses e N p.1 p.2 L
  max : ∀ ⦃J⦄, J = e.A ∨ J = e.B → Maximal J N p.1 p.2 L

theorem obs_evidence (e : Experiment) (n N : ℝ≥0) (ρ L : ℝ) :
    Observable (Evidence e n N ρ L) := by
  have he (p : Sample) : Evidence e n N ρ L p ↔
      (n:ℝ)^(1-ρ/8) ≤ p.1.2 ∧ p.1.2 ≤ (N:ℝ)/2 ∧ p.1.1 ∈ Truncation.sites n ∧
      Witnesses e N p.1 p.2 L ∧ Maximal e.A N p.1 p.2 L ∧ Maximal e.B N p.1 p.2 L := by
    constructor
    · exact fun h => ⟨h.start,h.stop,h.site,h.witnesses,h.max (.inl rfl),h.max (.inr rfl)⟩
    rintro ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
    exact ⟨h₁,h₂,h₃,h₄,by rintro J (rfl|rfl) <;> assumption⟩
  unfold Observable
  simp_rw [he,Set.ofPred_and]
  exact (measurableSet_le measurable_const measurable_fst.snd).inter
    ((measurableSet_le measurable_fst.snd measurable_const).inter
      (((Truncation.sites n).measurableSet.preimage measurable_fst.fst).inter
        (MeasurableSet.inter (obs_witnesses e N L)
          (MeasurableSet.inter (obs_maximal _ _ _) (obs_maximal _ _ _)))))

end Nest

end Coordinates

end Response

end
end KPZ
