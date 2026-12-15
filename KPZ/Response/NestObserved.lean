module

public import KPZ.Response.NestShift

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

def Observable (P : Sample → Prop) := MeasurableSet {p | P p}

variable {P Q : Sample → Prop}

theorem Observable.and (h : Observable P) (h' : Observable Q) :
    Observable (fun p => P p ∧ Q p) := MeasurableSet.inter h h'

theorem Observable.not (h : Observable P) : Observable (fun p => ¬P p) :=
  MeasurableSet.compl h

theorem Observable.imp (h : Observable P) (h' : Observable Q) :
    Observable (fun p => P p → Q p) := by
  simp only [imp_iff_not_or]
  exact MeasurableSet.union h.not h'

theorem obs_const (P : Prop) : Observable (fun _ => P) := MeasurableSet.const _

theorem obs_all {ι : Type} [Countable ι] {P : ι → Sample → Prop}
    (h : ∀ i, Observable (P i)) : Observable (fun p => ∀ i, P i p) := by
  rw [Observable,Set.ofPred_forall]
  exact MeasurableSet.iInter h

theorem obs_set {S : Set ℝ} (hS : S.Countable) {P : ℝ → Sample → Prop}
    (h : ∀ i ∈ S, Observable (P i)) : Observable (fun p => ∀ i ∈ S, P i p) := by
  simp only [Observable,Set.ofPred_forall]
  exact MeasurableSet.biInter hS h

theorem obs_ex {ι : Type} [Countable ι] {P : ι → Sample → Prop}
    (h : ∀ i, Observable (P i)) : Observable (fun p => ∃ i, P i p) := by
  rw [Observable,Set.ofPred_exists]
  exact MeasurableSet.iUnion h

variable {x z : Sample → ℤ} {a b : Sample → ℝ} {w f : List Move}

theorem obs_countable {ι : Type} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {x : Sample → ι} (hx : Measurable x)
    {P : Sample → ι → Prop} (h : ∀ i, Observable (fun p => P p i)) :
    Observable (fun p => P p (x p)) := by
  have he : {p | P p (x p)} = ⋃ i, x ⁻¹' {i} ∩ {p | P p i} := by ext; simp
  rw [Observable,he]
  exact MeasurableSet.iUnion fun i => (hx (measurableSet_singleton _)).inter (h i)

theorem obs_segment (ha : Measurable a) (hb : Measurable b)
    (hx : Measurable x) (w : List Move) :
    Observable (fun p => Segment (read p.2 (a p) (b p)) (x p) w) := by
  apply obs_countable hx (P := fun p i => Segment (read p.2 (a p) (b p)) i w)
  exact fun i => (Segment.measurable i w).preimage (read_measurable measurable_snd ha hb)

theorem obs_apart (ha : Measurable a) (hb : Measurable b)
    (hx : Measurable x) (hz : Measurable z) (w f : List Move) :
    Observable (fun p => Apart (read p.2 (a p) (b p)) (x p) w (z p) f) := by
  apply obs_countable hx (P := fun p i => Apart (read p.2 (a p) (b p)) i w (z p) f)
  intro i
  apply obs_countable hz (P := fun p j => Apart (read p.2 (a p) (b p)) i w j f)
  exact fun j => (Apart.measurable i w j f).preimage (read_measurable measurable_snd ha hb)

theorem obs_eq {α : Type} [MeasurableSpace α] [MeasurableEq α]
    {f g : Sample → α} (hf : Measurable f) (hg : Measurable g) :
    Observable (fun p => f p = g p) := measurableSet_eq_fun hf hg

theorem source_measurable (J : Prizes) (i : ℤ) :
    Measurable (fun p : Sample => source J p.1 i) :=
  measurable_const.sub measurable_fst.fst

theorem end_measurable (hx : Measurable x) (w : List Move) :
    Measurable (fun p => endpoint (x p) w) :=
  (measurable_of_countable fun i => endpoint i w).comp hx

theorem obs_part (N : ℝ≥0) (ha : Measurable a) (hb : Measurable b)
    (hx : Measurable x) (w : List Move) (i : ℤ) (f : List Move) :
    Observable (fun p => Part p.2 (-p.1.2) (a p) (b p) (N-p.1.2) (x p) w i f) :=
  obs_ex fun u => obs_ex fun v => (obs_const _).and
    ((obs_segment measurable_fst.snd.neg ha hx u).and
      ((obs_eq (end_measurable hx u) measurable_const).and
        ((obs_segment ha hb measurable_const f).and
          (obs_segment hb (measurable_const.sub measurable_fst.snd) measurable_const v))))

theorem obs_position (hx : Measurable x) (w : List Move) (i : ℤ) :
    Observable (fun p => Position p.2 (-p.1.2) (x p) w 0 i) :=
  obs_ex fun u => obs_ex fun _ => (obs_const _).and
    ((obs_segment measurable_fst.snd.neg measurable_const hx u).and
      (obs_eq (end_measurable hx u) measurable_const))

theorem obs_restricted (N r : ℝ≥0) (D : ℝ) (hx : Measurable x) (w : List Move) :
    Observable (fun p => Restricted p.2 p.1 N r D (x p) w) :=
  obs_ex fun i => obs_ex fun f =>
    (obs_part N measurable_const measurable_const hx w i f).and (obs_const _)

theorem value_measurable (J : Prizes) (N : ℝ≥0) :
    Measurable (fun p : Sample => Geometry.value J N p.1 p.2) :=
  (J.measurable_free.comp (measurable_join.comp (cuts_measurable _))).sub measurable_const

theorem total_measurable (J : Prizes) (N : ℝ≥0) (i : ℤ) (w : List Move) :
    Measurable (fun p : Sample => Geometry.total J N p.1 i w) := by
  unfold Geometry.total Band.earned
  fun_prop

theorem obs_near (J : Prizes) (N : ℝ≥0) (L : ℝ) (i : ℤ) (w : List Move) :
    Observable (fun p => Near J N p.1 p.2 L i w) :=
  (obs_const _).and ((obs_segment measurable_fst.snd.neg
    (measurable_const.sub measurable_fst.snd) (source_measurable J i) w).and
    (show Observable _ from measurableSet_le (value_measurable J N)
      ((total_measurable J N i w).add measurable_const)))

end Nest

end Coordinates

end Response

end
end KPZ
