module

public import KPZ.Response.RampMass
public import KPZ.Witness.Refine

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Harris ProbabilityTheory

namespace Ramp

open Exposure

variable {n : ℕ}

theorem joined_update {α : Type*} (r : Fin n → List α) (i : Fin n) :
    ∃ a b : List α, ∀ s, joined (Function.update r i s) = a ++ s ++ b := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      refine ⟨[],joined (Fin.tail r),fun s => ?_⟩
      rw [joined_succ,Function.update_self,Fin.tail_update_zero,List.nil_append]
    | succ i =>
      obtain ⟨a,b,h⟩ := ih (Fin.tail r) i
      refine ⟨r 0 ++ a,b,fun s => ?_⟩
      rw [joined_succ,Function.update_of_ne (Fin.succ_ne_zero i).symm,
        Fin.tail_update_succ,h]
      simp [List.append_assoc]

theorem Probe.hit_event (p : Probe n) : hit p.event = hit p.success ∘ restrict p.region := by
  ext1 s
  by_cases hs : restrict p.region s ∈ p.success
  · simp [hit,hs,show s ∈ p.event from hs]
  · simp [hit,hs,show s ∉ p.event from hs]

structure Exterior where
  start : ℤ
  first : History
  last : History

namespace Exterior

def full (e : Exterior) (r : Sequence n) :=
  (best (e.first ++ joined r ++ e.last) e.start : ℝ)

def deleted (e : Exterior) (D : Box) (r : Sequence n) :=
  (best (e.first ++ restrict D (joined r) ++ e.last) e.start : ℝ)

theorem lower (e : Exterior) (D : Box) (r : Sequence n) : e.deleted D r ≤ e.full r :=
  Nat.cast_le.mpr (best_mono (((restrict_sublist D (joined r)).append_left e.first).append_right
    e.last) e.start)

theorem full_increasing (e : Exterior) (r : Sequence n) (i : Fin n) :
    Increasing (fun s => e.full (Function.update r i s)) := by
  obtain ⟨a,b,he⟩ := joined_update r i
  intro p q hpq
  simp only [full,he]
  exact Nat.cast_le.mpr (best_mono ((((hpq.append_left a).append_right b).append_left
    e.first).append_right e.last) e.start)

theorem deleted_increasing (e : Exterior) (D : Box) (r : Sequence n) (i : Fin n) :
    Increasing (fun s => e.deleted D (Function.update r i s)) := by
  obtain ⟨a,b,he⟩ := joined_update r i
  intro p q hpq
  simp only [deleted,he]
  exact Nat.cast_le.mpr (best_mono (((((hpq.append_left a).append_right b).filter
    (· ∈ D)).append_left e.first).append_right e.last) e.start)

theorem deleted_integrable (e : Exterior) (B D : Box) (t : ℝ≥0) (r : Sequence n) (i : Fin n) :
    Integrable (fun s => e.deleted D (Function.update r i s)) (historyLaw B t) := by
  obtain ⟨a,b,he⟩ := joined_update r i
  have hi : Integrable (fun s : History => (s.length : ℝ)) (historyLaw B t) :=
    (Witness.length_law B t).integrable_comp_of_integrable (poisson_first_moment _).1
  let c := e.first.length + a.length + b.length + e.last.length
  apply (hi.add (integrable_const (c:ℝ))).mono' Measurable.of_discrete.aestronglyMeasurable
  filter_upwards with s
  rw [Real.norm_of_nonneg (by unfold deleted; positivity)]
  apply (e.lower _ _).trans
  simp only [full,he,Pi.add_apply]
  obtain ⟨w,hw,hh⟩ := best_attained (e.first ++ (a ++ s ++ b) ++ e.last) e.start
  rw [hh]
  have hs := hw.length_le
  simp only [List.length_append] at hs
  have hd := decision_bound e.start w
  have hl : score w ≤ s.length + c := by unfold c; omega
  exact_mod_cast hl

theorem deleted_independent (e : Exterior) {B D : Box} (t : ℝ≥0) (r : Sequence n)
    (p : Probe n) (hp : p.region ⊆ B) (hD : D ⊆ B) (hd : Disjoint p.region D) :
    IndepFun (hit p.event) (fun s => e.deleted D (Function.update r p.panel s)) (historyLaw B t) := by
  obtain ⟨a,b,he⟩ := joined_update r p.panel
  let g (s : History) :=
    (best (e.first ++ (restrict D a ++ s ++ restrict D b) ++ e.last) e.start : ℝ)
  have h₂ : (fun s => e.deleted D (Function.update r p.panel s)) = g ∘ restrict D := by
    ext1 s
    simp only [deleted,he,restrict_append,g,Function.comp_apply]
  rw [p.hit_event,h₂]
  exact (Harris.separated hp hD hd t).comp Measurable.of_discrete Measurable.of_discrete

def opportunity (e : Exterior) (D : Box) (A : ℝ) (p : Probe n) :=
  {r : Sequence n | e.full r ≤ e.deleted D r + A/2 ∧
    ∀ s ∈ p.event, e.deleted D r + A ≤ e.full (Function.update r p.panel s)}

theorem panel (e : Exterior) {B D : Box} {t : ℝ≥0} {A : ℝ} {p : Probe n}
    (hp : p.region ⊆ B) (hD : D ⊆ B) (hd : Disjoint p.region D) (hA : 0 < A)
    (ht : 0 < (historyLaw p.region t).real p.success) (hi : Increasing (hit p.success)) :
    Panel B t A e.full (e.deleted D) p.panel p.event (e.opportunity D A p) := by
  refine ⟨?_,fun r => ?_,fun r => e.deleted_integrable B D t r p.panel,
    fun r => e.deleted_independent t r p hp hD hd⟩
  · rw [← Probe.probability hp t] at ht
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty.mp he,measureReal_empty] at ht
    exact (lt_irrefl _ ht)
  · refine ⟨hA,fun _ => Nat.cast_nonneg _,fun _ => e.lower D _,e.full_increasing _ _,
      e.deleted_increasing _ _ _,?_,fun _ hr => hr.1,?_⟩
    · intro x y hxy
      rw [p.hit_event]
      exact hi (hxy.filter (· ∈ p.region))
    · intro x hx y hy
      simpa only [Function.update_idem] using hx.2 y hy

theorem bound (e : Exterior) {ι : Type*} {S : Finset ι} {P : ι → Probe n}
    {B D : Box} {t : ℝ≥0} {K A p : ℝ} (h : Overlap S P K)
    (hs : ∀ i ∈ S, (P i).region ⊆ B) (hD : D ⊆ B)
    (hd : ∀ i ∈ S, Disjoint (P i).region D)
    (hA : 0 < A) (hp : 0 < p) (hn : 0 < n)
    (ht : ∀ i ∈ S, p ≤ (historyLaw (P i).region t).real (P i).success)
    (hi : ∀ i ∈ S, Increasing (hit (P i).success)) :
    (law B t n).real (Frequent n S (fun i => e.opportunity D A (P i))) ≤
      4 * √(S.card * K) / (p*n) :=
  estimate h hs hA hp hn ht fun i hS =>
    e.panel (hs i hS) hD (hd i hS) hA (hp.trans_le (ht i hS)) (hi i hS)

end Exterior

end Ramp

end Response

end
end KPZ
