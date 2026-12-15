module

public import KPZ.Response.ReadUnit

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

def sequence (m l : ℤ) (y : Input) (s t : ℝ) (B : Box) : History :=
  (List.ofFn fun i : Fin (l-m).toNat => unit y s t (m+i.val) B).flatten

def read (y : Input) (s t : ℝ) : Slice := fun B =>
  if s ≤ t then sequence ⌊s⌋ ⌈t⌉ y s t B else []

theorem measurable_sequence (m l : ℤ) (B : Box) :
    Measurable (fun p : Input × Interval => sequence m l p.1 p.2.1 p.2.2 B) := by
  let f := fun u : Fin (l-m).toNat → History => (List.ofFn u).flatten
  exact (measurable_of_countable f).comp (Measurable.of_eval fun i =>
    measurable_unit (m+i.val) B)

theorem measurable_read : Measurable (fun p : Input × Interval => read p.1 p.2.1 p.2.2) := by
  refine Measurable.of_eval fun B => ?_
  have hf : Measurable (fun p : (ℤ × ℤ) × Input × Interval =>
      sequence p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2 B) :=
    measurable_from_prod_countable_right fun i => measurable_sequence i.1 i.2 B
  have hg : Measurable (fun p : Input × Interval => ((⌊p.2.1⌋,⌈p.2.2⌉),p)) :=
    ((Int.floor_mono.measurable.comp (measurable_fst.comp measurable_snd)).prodMk
      (Int.ceil_mono.measurable.comp (measurable_snd.comp measurable_snd))).prodMk measurable_id
  exact Measurable.ite (measurableSet_le (measurable_fst.comp measurable_snd)
    (measurable_snd.comp measurable_snd)) (hf.comp hg) measurable_const

@[fun_prop] theorem read_measurable {Ω : Type*} [MeasurableSpace Ω] {f : Ω → Input}
    {s t : Ω → ℝ} (hf : Measurable f) (hs : Measurable s) (ht : Measurable t) :
    Measurable (fun x => read (f x) (s x) (t x)) :=
  measurable_read.comp (hf.prodMk (hs.prodMk ht))

private theorem exact_sequence {s t : ℝ} (hs : s ≤ t) {m l : ℤ} (hm : (m:ℝ) ≤ s)
    (hl : t ≤ (l:ℝ)) (B : Box) :
    ∀ᵐ ξ ∂process, sequence m l (observe ξ) s t B = ξ (s,t) B := by
  let v := fun k : ℕ => project s t ((m:ℝ)+k)
  have hv : Monotone v := fun _ _ h =>
    project_mono s t (add_le_add_right (Nat.cast_le.mpr h) _)
  have h₀ : v 0 = s := by simpa [v] using project_left (t := t) hm
  have hml : m ≤ l := by exact_mod_cast (hm.trans (hs.trans hl))
  have h₁ : v (l-m).toNat = t := by
    have he : m+((l-m).toNat:ℤ) = l := by omega
    have he' : (m:ℝ)+(l-m).toNat = l := by exact_mod_cast he
    exact project_right hs (hl.trans_eq he'.symm)
  filter_upwards [join_rows v hv (l-m).toNat B,ae_all_iff.mpr
    (fun j => exact_unit s t hs j B)] with ξ hj hξ
  rw [h₀,h₁] at hj
  unfold sequence
  rw [← hj]
  congr 2
  funext i
  simpa [v,add_assoc] using hξ (m+i.val)

/-- For each deterministic interval, reading the counts gives the same
history in every finite spatial box almost surely. -/
theorem read_observe (s t : ℝ) : ∀ᵐ ξ ∂process, read (observe ξ) s t = ξ (s,t) := by
  by_cases hs : s ≤ t
  · filter_upwards [ae_all_iff.mpr (exact_sequence hs (Int.floor_le s) (Int.le_ceil t))]
      with ξ hh
    exact funext fun B => (ite_eq_left hs).trans (hh B)
  filter_upwards [inactive (not_le.mp hs).le] with ξ hh
  rw [hh]
  exact funext fun _ => ite_eq_right hs

theorem read_law (s t : ℝ) :
    MeasurePreserving (fun y => read y s t) law (clocks (duration s t)) := by
  have hm : Measurable (fun y => read y s t) := by fun_prop
  refine ⟨hm,?_⟩
  rw [← observe_law.map_eq,Measure.map_map hm measurable_observe,← (clock_law s t).map_eq]
  exact Measure.map_congr (read_observe s t)

def timeline (y : Input) : Timeline := fun I => read y I.1 I.2

@[fun_prop] theorem measurable_timeline : Measurable timeline :=
  Measurable.of_eval fun _ => read_measurable measurable_id measurable_const measurable_const

theorem timeline_law : MeasurePreserving timeline law process := by
  refine ⟨measurable_timeline,IsProjectiveLimit.unique ?_
    (show IsProjectiveLimit process (fun J => process.map J.restrict) from fun _ => rfl)⟩
  intro J
  rw [← observe_law.map_eq,Measure.map_map measurable_timeline measurable_observe,
    Measure.map_map J.measurable_restrict (measurable_timeline.comp measurable_observe)]
  refine Measure.map_congr ?_
  filter_upwards [ae_all_iff.mpr (fun i : J => read_observe i.val.1 i.val.2)] with ξ h
  exact funext h

theorem local_read {y w : Input} {s t : ℝ} {B : Box}
    (h : ∀ m : ℤ, ⌊s⌋ ≤ m → m < ⌈t⌉ → ∀ x ∈ B, y (m,x) = w (m,x)) :
    read y s t B = read w s t B := by
  by_cases hs : s ≤ t
  · rw [read,read,ite_eq_left hs,ite_eq_left hs,sequence,sequence]
    congr 2
    funext i
    have hh := h (⌊s⌋+i.val) (by omega) (by omega)
    unfold unit
    congr 1
    funext n
    congr 2
    funext j
    rw [piece,piece]
    split
    · exact congrArg (atom B) (funext fun x => by rw [hh x.val x.property])
    · rfl
  rw [read,read,ite_eq_right hs,ite_eq_right hs]

end Coordinates

end Response

end
end KPZ
