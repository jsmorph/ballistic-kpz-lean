module

public import KPZ.Response.CylinderPrice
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

namespace Prices

def full (e : Prices) (r : Sequence n) :=
  e.maximum (joined r)

def deleted (e : Prices) (D : Box) (r : Sequence n) :=
  e.maximum (restrict D (joined r))

theorem lower (e : Prices) (D : Box) (r : Sequence n) : e.deleted D r ≤ e.full r :=
  e.mono (restrict_sublist D (joined r))

theorem full_increasing (e : Prices) (r : Sequence n) (i : Fin n) :
    Increasing (fun s => e.full (Function.update r i s)) := by
  obtain ⟨a,b,he⟩ := joined_update r i
  intro p q hpq
  simp only [full,he]
  exact e.mono ((hpq.append_left a).append_right b)

theorem deleted_increasing (e : Prices) (D : Box) (r : Sequence n) (i : Fin n) :
    Increasing (fun s => e.deleted D (Function.update r i s)) := by
  obtain ⟨a,b,he⟩ := joined_update r i
  intro p q hpq
  simp only [deleted,he]
  exact e.mono (((hpq.append_left a).append_right b).filter (· ∈ D))

theorem deleted_integrable (e : Prices) (B D : Box) (t : ℝ≥0) (r : Sequence n) (i : Fin n) :
    Integrable (fun s => e.deleted D (Function.update r i s)) (historyLaw B t) := by
  obtain ⟨a,b,he⟩ := joined_update r i
  have hi : Integrable (fun s : History => (s.length : ℝ)) (historyLaw B t) :=
    (Witness.length_law B t).integrable_comp_of_integrable (poisson_first_moment _).1
  obtain ⟨K,hK,h⟩ := e.bounded
  apply (hi.add (integrable_const (K+a.length+b.length))).mono' Measurable.of_discrete.aestronglyMeasurable
  filter_upwards with s
  rw [Real.norm_of_nonneg (show 0 ≤ e.deleted D (Function.update r i s) from e.nonneg _)]
  apply (e.lower _ _).trans
  simp only [full,he,Pi.add_apply]
  apply (bound hK h _).trans
  simp only [List.length_append,Nat.cast_add]
  linarith

theorem deleted_independent (e : Prices) {B D : Box} (t : ℝ≥0) (r : Sequence n)
    (p : Probe n) (hp : p.region ⊆ B) (hD : D ⊆ B) (hd : Disjoint p.region D) :
    IndepFun (hit p.event) (fun s => e.deleted D (Function.update r p.panel s)) (historyLaw B t) := by
  obtain ⟨a,b,he⟩ := joined_update r p.panel
  let g (s : History) :=
    e.maximum (restrict D a ++ s ++ restrict D b)
  have h₂ : (fun s => e.deleted D (Function.update r p.panel s)) = g ∘ restrict D := by
    ext1 s
    simp only [deleted,he,restrict_append,g,Function.comp_apply]
  rw [p.hit_event,h₂]
  exact (Harris.separated hp hD hd t).comp Measurable.of_discrete Measurable.of_discrete

def opportunity (e : Prices) (D : Box) (A : ℝ) (p : Probe n) :=
  {r : Sequence n | e.full r ≤ e.deleted D r + A/2 ∧
    ∀ s ∈ p.event, e.deleted D r + A ≤ e.full (Function.update r p.panel s)}

theorem panel (e : Prices) {B D : Box} {t : ℝ≥0} {A : ℝ} {p : Probe n}
    (hp : p.region ⊆ B) (hD : D ⊆ B) (hd : Disjoint p.region D) (hA : 0 < A)
    (ht : 0 < (historyLaw p.region t).real p.success) (hi : Increasing (hit p.success)) :
    Panel B t A e.full (e.deleted D) p.panel p.event (e.opportunity D A p) := by
  refine ⟨?_,fun r => ?_,fun r => e.deleted_integrable B D t r p.panel,
    fun r => e.deleted_independent t r p hp hD hd⟩
  · rw [← Probe.probability hp t] at ht
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty.mp he,measureReal_empty] at ht
    exact (lt_irrefl _ ht)
  · refine ⟨hA,fun _ => e.nonneg _,fun _ => e.lower D _,e.full_increasing _ _,
      e.deleted_increasing _ _ _,?_,fun _ hr => hr.1,?_⟩
    · intro x y hxy
      rw [p.hit_event]
      exact hi (hxy.filter (· ∈ p.region))
    · intro x hx y hy
      simpa only [Function.update_idem] using hx.2 y hy

theorem probe_bound (e : Prices) {ι : Type*} {S : Finset ι} {P : ι → Probe n}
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

end Prices

end Ramp

end Response

end
end KPZ
