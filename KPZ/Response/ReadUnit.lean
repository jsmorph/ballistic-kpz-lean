module

public import KPZ.Response.ReadBins

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

open scoped Classical

theorem join_rows (v : ℕ → ℝ) (hv : Monotone v) (N : ℕ) (B : Box) :
    ∀ᵐ ξ ∂process, (List.ofFn fun i : Fin N => ξ (v i,v (i.val+1)) B).flatten = ξ (v 0,v N) B := by
  induction N with
  | zero =>
    filter_upwards [inactive (le_refl (v 0))] with ξ h
    rw [h,List.ofFn_zero]
    rfl
  | succ n ih =>
    filter_upwards [ih,concat (hv (Nat.zero_le n)) (hv (Nat.le_succ n))] with ξ h he
    rw [he,join,List.ofFn_succ',List.concat_eq_append,List.flatten_append,
      List.flatten_singleton]
    exact congrArg (· ++ ξ (v n,v (n+1)) B) h

def stable (p : ℕ → History) : History :=
  if h : ∃ r, ∀ᶠ n in atTop, p n = r then h.choose else []

private theorem stable_eq {p : ℕ → History} {r : History} (h : ∀ᶠ n in atTop, p n = r) :
    stable p = r := by
  have he : ∃ r, ∀ᶠ n in atTop, p n = r := ⟨r,h⟩
  obtain ⟨_,h₁,h₂⟩ := (he.choose_spec.and h).exists
  rw [stable,dite_eq_left he]
  exact h₁.symm.trans h₂

private theorem measurable_stable : Measurable stable := by
  let E := fun r : History => {p : ℕ → History | ∀ᶠ n in atTop, p n = r}
  have hm (r) : MeasurableSet (E r) := by
    simp only [E,eventually_atTop,Set.ofPred_exists,Set.ofPred_forall]
    exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun _ => measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  apply measurable_to_countable'
  intro r
  have he : stable ⁻¹' {r} = E r ∪ ((⋃ u, E u)ᶜ ∩ {p : ℕ → History | [] = r}) := by
    ext p
    by_cases hp : ∃ u, p ∈ E u
    · obtain ⟨u,hu⟩ := hp
      have hh := stable_eq hu
      change stable p = r ↔ p ∈ E r ∨ _
      constructor
      · intro h
        exact Or.inl (h ▸ hh.symm ▸ hu)
      · rintro (h|h)
        · exact stable_eq h
        · exact (h.1 (Set.mem_iUnion.mpr ⟨u,hu⟩)).elim
    · have hh : stable p = [] := dite_eq_right hp
      simp [hh,not_exists.mp hp]
  rw [he]
  exact (hm r).union ((MeasurableSet.iUnion hm).compl.inter (MeasurableSet.const _))

def unit (y : Input) (s t : ℝ) (m : ℤ) (B : Box) : History :=
  stable fun n => (List.ofFn (piece y s t m B n)).flatten

theorem measurable_unit (m : ℤ) (B : Box) :
    Measurable (fun p : Input × Interval => unit p.1 p.2.1 p.2.2 m B) := by
  unfold unit
  apply measurable_stable.comp
  apply Measurable.of_eval
  intro n
  let f := fun u : Fin (2^n) → History => (List.ofFn u).flatten
  apply (measurable_of_countable f).comp
  apply Measurable.of_eval
  intro j
  have hs : MeasurableSet {p : Input × Interval | p.2.1 ≤ date m n j} :=
    measurableSet_le (by fun_prop) measurable_const
  have ht : MeasurableSet {p : Input × Interval | date m n (j.val+1) ≤ p.2.2} :=
    measurableSet_le measurable_const (by fun_prop)
  exact Measurable.ite (hs.inter ht)
      ((measurable_of_countable (atom B)).comp (by fun_prop)) measurable_const

theorem exact_unit (s t : ℝ) (hs : s ≤ t) (m : ℤ) (B : Box) :
    ∀ᵐ ξ ∂process, unit (observe ξ) s t m B =
      ξ (project s t m,project s t ((m:ℝ)+1)) B := by
  have hj (n : ℕ) := join_rows (project s t ∘ date m n)
    ((project_mono _ _).comp (date_mono _ _).monotone) (2^n) B
  filter_upwards [exact_pieces s t hs m B,ae_all_iff.mpr hj] with ξ hh h
  apply stable_eq
  filter_upwards [hh] with n hn
  have he := h n
  simp only [Function.comp_apply,date_start,date_end] at he
  rw [funext hn]
  exact he

end Coordinates

end Response

end
end KPZ
