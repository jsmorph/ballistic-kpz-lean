module

public import KPZ.Delay.Favorable

@[expose] public section

namespace KPZ.Delay

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

variable {d x y j : ℤ} {k l m : ℕ} {p q r : History} {i : Bool} {b : ℝ} {M : ℕ}

theorem best_skip (hx : x ∉ p) (q : History) : best (p ++ q) x = best q x := by
  apply le_antisymm _ (best_mono (List.sublist_append_right _ _) x)
  obtain ⟨w,hw,e⟩ := best_attained (p ++ q) x
  have skip {w} (g : Path (p ++ q) x w) : Path q x w := by
    clear hw e
    induction p with
    | nil => exact g
    | cons j p ih =>
      simp only [List.mem_cons,not_or] at hx
      cases g with
      | skip _ hp => exact ih hx.2 hp
      | act a _ => exact (hx.1 rfl).elim
  exact e.le.trans (skip hw).le_best

theorem First.continue (h : First d i j p (q ++ restrict (window 0 M) r) k l)
    (hb : Favor d i (p ++ j::(q ++ restrict (window 0 M) r)) b)
    (hd : 0 < d) (hq : neighbor i j ∉ q) :
    ∃ z, Leg (relabel M d b (p ++ j::q) r) (shift (!i) (neighbor i j)) z
      (best (q ++ restrict (window 0 M) r) (neighbor i j)) := by
  rw [best_skip hq]
  obtain ⟨z,hz⟩ := leg_best (restrict (window 0 M) r) (neighbor i j)
  have hp : Leg (p ++ j::q) (source d (!i)) (neighbor i j) l := by
    simpa using h.wait.append (Leg.wait (j::q) _)
  have he := h.ew
  rw [best_skip hq] at he
  have ha := hp.append hz
  rw [List.append_assoc,List.cons_append,← he] at ha
  have hl := hb.leads ha
  rw [show p ++ j::(q ++ restrict (window 0 M) r) =
    (p ++ j::q) ++ restrict (window 0 M) r by simp] at hl
  exact ⟨_,transport hd hp hz hl (by simp [he])⟩

theorem relabel_extra (M : ℕ) (d : ℤ) (b : ℝ) (p r : History) :
    relabel M d b p (extra M :: r) = cut M d b p :: relabel M d b p r := by
  simp only [relabel,restrict_cons,extra_out,↓reduceIte,send,List.append_nil,restrict_nil]

theorem First.gain {s : History} (h : First d i j (restrict (window 0 M) p)
      (restrict (window 0 M) (q ++ s) ++ restrict (window 0 M) r) k l)
    (hb : Favor d i (restrict (window 0 M) p ++
      j::(restrict (window 0 M) (q ++ s) ++ restrict (window 0 M) r)) b)
    (hd : 0 < d) (hj : j ∈ window 0 M) (hy : neighbor i j ∈ window 0 M)
    (h₁ : j ∉ restrict (window 0 M) (q ++ s)) (h₂ : neighbor i j ∉ restrict (window 0 M) (q ++ s)) :
    maximum d b (restrict (window 0 M) p ++ j::(restrict (window 0 M) (q ++ s) ++
        restrict (window 0 M) r)) + 1/2 ≤
      lagged d b (relabel M d b [] (p ++ j::(q ++ extra M::(s ++ extra M::r)))) := by
  have hp := transport_full hd (h.jump_leads hb)
  obtain ⟨z,hz⟩ := h.continue hb hd h₂
  have hq := Leg.wait (relabel M d b (restrict (window 0 M) p ++ [j]) q) (vacant i j)
  obtain ⟨hu,hv⟩ := vacant_step i j
  have hv' : Leg ([vacant i j] ++
      relabel M d b (restrict (window 0 M) p ++ j :: restrict (window 0 M) q) s ++ [vacant i j])
      (vacant i j) (shift (!i) (neighbor i j)) 1 :=
    hv.mono (List.sublist_append_left [vacant i j] _ |>.append_right [vacant i j])
  have he := hp.append (hu.append (hq.append (hv'.append hz)))
  have hfix := h.fixed hb hd hj hy h₁ h₂
  rw [restrict_append,List.mem_append,not_or] at h₁ h₂
  have hfix₀ := h.fixed hb hd hj hy h₁.1 h₂.1
  rw [relabel_append]
  conv_rhs =>
    arg 3
    arg 2
    rw [relabel,relabel_append,relabel_extra,relabel_append,relabel_extra]
  rw [restrict_append] at hfix
  simp only [List.nil_append,List.append_assoc,List.cons_append,restrict_cons,hj,
    ↓reduceIte,restrict_nil,(h.jump_leads hb).send_eq hd hj,hfix₀,hfix]
  have he' := le_lagged he b
  rw [hb.top,h.ew]
  push_cast at he' ⊢
  simp only [restrict_append,List.append_assoc,List.cons_append,List.nil_append] at he' ⊢
  linarith only [he',(h.prices hb).2]

end
end KPZ.Delay
