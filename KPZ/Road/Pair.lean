module

public import KPZ.Road.Excess
public import KPZ.Road.Covariance
public import KPZ.Road.Vacant

@[expose] public section

namespace KPZ.Road

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty

/-- Two paths with common endpoints.  The first traverses a strip of bits that
the second path and its rule avoid. -/
structure Bypass (r t : Route) (S : Finset Point) (j a x : ℤ) (L n m : ℕ) : Prop where
  start : ∀ ω, r.site ω j = t.site ω j
  finish : ∀ ω, r.site ω (j+L) = t.site ω (j+L)
  inside : j ≤ a ∧ a+m ≤ j+L
  entrance : ∀ ω, (r.site ω a - x).natAbs ≤ n
  visits : ∀ ω (i : ℕ), i < m → (a+i,r.site ω (a+i)) ∈ S
  avoids : ∀ p ∈ S, t.Avoids p
  size : S.card ≤ 10*n*m

def sensitive (S : Finset Point) (F : Inputs → ℝ) (ω : Inputs) :=
  S.filter fun p => ω.1 p.1 p.2 = false ∧ F ω + 1/2 ≤ F (setBit p true ω)

namespace Bypass

variable {r t : Route} {S : Finset Point} {j a x : ℤ} {L n m Λ : ℕ} {ω : Inputs}

theorem many (h : Bypass r t S j a x L n m) (hΛ : 0 < Λ)
    (hv : vacant n m a x ω) (hr : r.defect Λ j L ω ≤ 1/2)
    (ht : t.defect Λ j L ω ≤ 1/2) (hl : t.excess Λ j L ω ≤ t.defect Λ j L ω) :
    (m:ℝ)/2 ≤ (sensitive S (t.excess Λ j L) ω).card := by
  let P (i : ℕ) : Point := (a+i,r.site ω (a+i))
  let V := (Finset.range m).filter fun i : ℕ => ω.1 (a+i) (r.site ω (a+i)) = false
  have hm : m ≤ 2*V.card := hv _ (r.steps ω) (h.entrance ω)
  have hc : V.card ≤ (sensitive S (t.excess Λ j L) ω).card := by
    apply Finset.card_le_card_of_injOn P
    · intro i hi
      obtain ⟨hi,he⟩ := Finset.mem_filter.mp hi
      have hi' := Finset.mem_range.mp hi
      have hp : P i ∈ S := h.visits ω _ hi'
      refine Finset.mem_filter.mpr ⟨hp,he,?_⟩
      have := h.inside
      exact Route.bonus_excess (r := r) (i := a+i) hΛ (h.avoids _ hp) (by omega)
        (by omega) he (h.start ω) (h.finish ω) hr ht hl
    · intro i _ k _ hk
      simpa [P] using congrArg Prod.fst hk
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<2),mul_comm]
  exact_mod_cast (hm.trans (Nat.mul_le_mul_left 2 hc))

theorem floor (h : Bypass r t S j a x L n (n*Λ^10)) (hΛ : 3 ≤ Λ) (hn : 0 < n) :
    1/10000 ≤ r.budget Λ j L + t.budget Λ j L := by
  have hp : 0 < Λ := by omega
  have hr := r.defect_nonneg hp j L
  have ht := t.defect_nonneg hp j L
  have hl := t.excess_le_defect hp j L
  by_contra! hh
  let m := n*Λ^10
  let E := {ω | (m:ℝ)/2 ≤ (sensitive S (t.excess Λ j L) ω).card}
  let V := {ω | ¬vacant n m a x ω}
  let D := {ω | 1/2 ≤ r.defect Λ j L ω + t.defect Λ j L ω}
  have hf : 1 ≤ (inputs Λ).real E + ((inputs Λ).real V + (inputs Λ).real D) := by
    apply le_trans _ ((measureReal_union_le _ _).trans
      (add_le_add le_rfl (measureReal_union_le _ _)))
    rw [← probReal_univ (μ := inputs Λ)]
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [hr,ht,hl] with ω hr ht hl
    intro _
    by_cases hv : vacant n m a x ω
    · by_cases hd : 1/2 ≤ r.defect Λ j L ω + t.defect Λ j L ω
      · exact Or.inr (Or.inr hd)
      exact Or.inl (h.many hp hv (by linarith) (by linarith) hl)
    exact Or.inr (Or.inl hv)
  have hv : (inputs Λ).real V ≤ 1/4 :=
    vacant_failure hΛ hn (Nat.le_mul_of_pos_right _ (by positivity)) a x
  have hd : 1/2 * (inputs Λ).real D ≤ r.budget Λ j L + t.budget Λ j L := by
    unfold Route.budget
    have hi := (r.defect_regular Λ j L).2
    have hj := (t.defect_regular Λ j L).2
    rw [← integral_add hi hj]
    exact mul_meas_ge_le_integral_of_nonneg
      (hr.and ht |>.mono fun _ he => add_nonneg he.1 he.2) (hi.add hj) _
  have hc := covariance_floor hp hn h.size (t.measurable_excess _ _ _) (t.excess_range _ _ _)
    (fun ω p hS => (h.avoids p hS).excess _ _ _ _)
    (show 1/2 ≤ (inputs Λ).real E by linarith)
  linarith [hc.trans (t.integral_excess hp j L),r.budget_nonneg hp j L]

end Bypass

end
end KPZ.Road
