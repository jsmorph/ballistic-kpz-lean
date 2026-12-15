module

public import KPZ.Delay.Relabel

@[expose] public section

namespace KPZ.Delay

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

variable {M k l m : ℕ} {d x y z j : ℤ} {p q r : History} {i : Bool} {b : ℝ}

theorem Leads.step (h : Leads d b p i x k) (hd : 0 < d) (hj : j ∈ window 0 M)
    (he : Leg [j] x y l) :
    Leg [send M (cut M d b p) j] (shift i x) (shift i y) l := by
  rcases leg_step he with ⟨rfl,rfl⟩|⟨rfl,h⟩
  · exact Leg.wait _ _
  rw [Leads.send_eq ‹Leads d b p i x k› hd hj]
  apply (Reversal.step_iff _ _ _).mpr
  cases i <;> simp only [shift, Bool.false_eq_true, ↓reduceIte] <;> omega

theorem transport (hd : 0 < d) (hp : Leg p (source d i) x k)
    (hr : Leg (restrict (window 0 M) r) x y l)
    (h : Leads d b (p ++ restrict (window 0 M) r) i y m) (hm : m ≤ k+l) :
    Leg (relabel M d b p r) (shift i x) (shift i y) l := by
  induction r generalizing p x k l with
  | nil =>
    obtain ⟨w,hw,e,v⟩ := hr
    cases hw
    simp only [endpoint,score,Nat.le_zero] at e v
    subst y l
    exact Leg.wait _ _
  | cons j r ih =>
    by_cases hj : j ∈ window 0 M
    · have hs : restrict (window 0 M) (j::r) = [j] ++ restrict (window 0 M) r := by
        simp [restrict_cons,hj]
      have hlead := h.before hp hr hm
      rw [hs,Reversal.leg_append] at hr
      obtain ⟨z,u,v,hu,hv,hl⟩ := hr
      have h₁ := hlead.step hd hj hu
      rw [hs,← List.append_assoc] at h
      have h₂ := ih (hp.append hu) hv h (by omega)
      simp only [relabel,restrict_cons,hj,↓reduceIte,restrict_nil]
      exact leg_reduce (h₁.append h₂) hl
    · simp only [relabel,restrict_cons,hj,↓reduceIte,restrict_nil,List.append_nil] at h hr ⊢
      exact (ih hp hr h hm).mono (List.sublist_cons_of_sublist _ (List.Sublist.refl _))

theorem transport_full (hd : 0 < d) (h : Leads d b (restrict (window 0 M) r) i x k) :
    Leg (relabel M d b [] r) (shift i (source d i)) (shift i x) k :=
  transport hd (Leg.wait [] _) h.path h (by omega)

theorem dominant (hd : 0 < d) (hb : ordinary b) (M : ℕ) (r : History) :
    maximum d b (restrict (window 0 M) r) ≤ lagged d b (relabel M d b [] r) := by
  obtain ⟨i,e,h⟩ := favorable hb d (restrict (window 0 M) r)
  obtain ⟨x,hx⟩ := leg_best (restrict (window 0 M) r) (source d i)
  rw [e] at h ⊢
  apply le_lagged (transport_full hd (i := i) (x := x) ⟨hx,?_⟩) b
  intro n hn
  exact lt_of_le_of_lt (add_le_add_left (Nat.cast_le.mpr (leg_bound hn)) _) h

theorem relabel_law (M : ℕ) (d : ℤ) (b : ℝ) (t : ℝ≥0) :
    MeasurePreserving (relabel M d b []) (historyLaw (extended M) t)
      (historyLaw (extended M) t) := by
  refine ⟨.of_discrete,?_⟩
  ext E hE
  rw [Measure.map_apply .of_discrete hE,← lintegral_indicator_one hE,
    ← lintegral_indicator_one (Measurable.of_discrete hE),history_integral,history_integral]
  exact tsum_congr fun n => congrArg (_ * ·) (relabel_sum M d b [] n (E.indicator fun _ => (1:ℝ≥0∞)))

end
end KPZ.Delay
