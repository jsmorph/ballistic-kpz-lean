module

public import KPZ.PassageLimit
public import KPZ.Translation

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology
open scoped NNReal ENNReal Classical
noncomputable section

namespace Target

variable {P Q R : Target} {B : Box}

def after (P : Target) (r : History) : Target where
  hit s := P.hit (r ++ s)
  mono h := P.mono (h.append_left r)

theorem Reachable.after (h : P.Reachable) (r : History) : (P.after r).Reachable := by
  obtain ⟨_,_,w,_,hw⟩ := h
  exact reachable_of_word (w := w) (P.mono (List.sublist_append_right r w) hw)

theorem cost_after (P : Target) (B : Box) (r s : History) :
    (P.after r).cost B s = P.cost B (r ++ s) := by
  unfold cost
  apply iSup_congr
  intro n
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [remaining,remaining.eq_2 P B (r ++ s) n]
    simp only [ih,List.append_assoc]
    rfl

def residual (P : Target) (r : History) := (P.after r).meanTime

theorem residual_nil (P : Target) : P.residual [] = P.meanTime := by
  have he : P.after [] = P := by cases P; rfl
  rw [residual,he]

theorem Reachable.residual_limit (h : P.Reachable) (r : History) :
    Tendsto (fun B => P.cost B r) atTop (𝓝 (P.residual r)) := by
  apply (h.after r).cost_limit.congr
  intro B
  simp only [cost_after,List.append_nil]

theorem Reachable.residual_le (h : P.Reachable) (r : History) :
    P.residual r ≤ P.meanTime :=
  meanTime_mono h (fun s => P.mono (List.sublist_append_right r s))

theorem Feasible.partial_drop (h : P.Feasible B) {A : Box} (hA : A ⊆ B) (r : History) :
    ∑ i ∈ A, P.drop B r i ≤ 1 := by
  apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg hA fun i _ _ => h.drop_nonneg r i)
  by_cases hr : P.hit r
  · simp [drop_hit hr]
  exact (h.sum_drop hr).le

theorem Reachable.residual_drift (h : P.Reachable) (A : Box) (r : History) :
    ∑ i ∈ A, (P.residual r - P.residual (r ++ [i])) ≤ 1 := by
  apply le_of_tendsto (tendsto_finsetSum A fun i _ =>
    (h.residual_limit r).sub (h.residual_limit (r ++ [i])))
  filter_upwards [h.eventually,eventually_ge_atTop A] with B hB hA
  exact hB.partial_drop hA r

theorem Feasible.compare (h : P.Feasible B) (F : History → ℝ) (L M : ℝ)
    (hF : ∀ r, F r ≤ L) (hp : ∀ r, P.hit r → F r ≤ M)
    (hd : ∀ r, ∑ i ∈ B, (F r - F (r ++ [i])) ≤ 1) (s : History) :
    F s ≤ P.cost B s + M := by
  suffices hb : ∀ ε : ℝ, 0 < ε → F s ≤ (1 + ε) * P.cost B s + M by
    have hl := (((tendsto_id (α := ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0) (a := 0))).const_add 1).mul_const (P.cost B s)
    have hlim := hl.add_const M
    simp only [add_zero,one_mul] at hlim
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact hb ε hε
  intro ε hε
  let G (r : History) := F r - (1+ε) * P.cost B r
  let U := ⨆ r, G r
  have hu : BddAbove (Set.range G) := by
    refine ⟨L,?_⟩
    rintro _ ⟨r,rfl⟩
    exact (sub_le_self _ (mul_nonneg (by positivity) (h.nonneg r))).trans (hF r)
  have hU (r) : G r ≤ U := le_ciSup hu r
  by_contra! hs
  have hm : M < U := lt_of_lt_of_le (by unfold G; linarith) (hU s)
  have he : max M (U - ε / B.card) < U :=
    max_lt hm (sub_lt_self _ (div_pos hε h.card_pos))
  obtain ⟨_,⟨r,rfl⟩,hr⟩ := exists_lt_of_lt_csSup (Set.range_nonempty G) he
  have hn : ¬P.hit r := by
    intro hh
    have h1 := (max_lt_iff.mp hr).1
    rw [show G r = F r by simp [G,P.cost_hit B hh]] at h1
    exact h1.not_ge (hp _ hh)
  have hstep : -ε < ∑ i ∈ B, (G r - G (r ++ [i])) := by
    calc
      _ = ∑ _i ∈ B, -(ε / B.card) := by
        rw [Finset.sum_const,nsmul_eq_mul,mul_neg,mul_div_cancel₀ _ h.card_pos.ne']
      _ < _ := Finset.sum_lt_sum_of_nonempty h.1 fun i _ => by
        linarith [(max_lt_iff.mp hr).2,hU (r ++ [i])]
  have heq : ∑ i ∈ B, (G r - G (r ++ [i])) =
      ∑ i ∈ B, (F r - F (r ++ [i])) - (1+ε) * ∑ i ∈ B, P.drop B r i := by
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold G drop
    ring
  rw [heq,h.sum_drop hn] at hstep
  linarith [hd r]

theorem Reachable.relabel_le (h : P.Reachable) (e : ℤ ≃ ℤ)
    (hp : ∀ r, P.hit r → Q.hit (r.map e)) : Q.meanTime ≤ P.meanTime := by
  have hm : ∀ t : ℝ, Q.tail t ≤ P.tail t := by
    intro t
    unfold tail
    rw [← (relabel_clocks e.symm t.toNNReal).measure_preimage
      (s := {ω | ¬Q.arrived ω}) Q.measurable_arrived.compl.nullMeasurableSet]
    refine measure_mono fun ω hn ⟨B,hb⟩ => hn ?_
    refine ⟨(boxes e.symm).symm B,?_⟩
    simpa [relabel] using hp _ hb
  exact ENNReal.toReal_mono h.finite (lintegral_mono hm)

theorem Reachable.subadd (hP : P.Reachable) (hQ : Q.Reachable)
    (hx : ∀ r, P.hit r → ∃ e : ℤ ≃ ℤ, ∀ s, Q.hit s → R.hit (r ++ s.map e)) :
    R.meanTime ≤ P.meanTime + Q.meanTime := by
  have hR : R.Reachable := by
    obtain ⟨_,_,r,_,hr⟩ := hP
    obtain ⟨_,_,s,_,hs⟩ := hQ
    obtain ⟨e,he⟩ := hx r hr
    exact reachable_of_word (he s hs)
  have hp (r) (hr : P.hit r) : R.residual r ≤ Q.meanTime := by
    obtain ⟨e,he⟩ := hx r hr
    exact hQ.relabel_le (Q := R.after r) e he
  apply ge_of_tendsto (hP.cost_limit.add_const Q.meanTime)
  filter_upwards [hP.eventually] with B hB
  rw [← R.residual_nil]
  exact hB.compare R.residual R.meanTime Q.meanTime hR.residual_le hp (hR.residual_drift B) []

end Target
end
end KPZ
