module

public import KPZ.Later.Price

@[expose] public section

namespace KPZ.Later

open MeasureTheory Set Filter Penalty Road Local Junction
open scoped Classical
noncomputable section

variable {d c : Setup} {i j k t : ℤ} {ω : Inputs} {n m : ℕ}
variable {Λ : ℕ} {ε η C : ℝ} {z : Environment} {r : Route}
variable {A B : ℕ → Setup} {U : Ultrafilter ℕ} {J P T : ℕ} {κ K : ℝ}

namespace Periods

variable (h : Periods (U:Filter ℕ) A B) (hs : Spacing J P)
  (hκ : 0 < κ) (hK : Hull.Supports (U:Filter ℕ) A P κ K)

include h hs hκ hK

theorem no_slow (ht : 0 < T) :
    Trace.NoSlow (U:Filter ℕ) A P (fun n => (path (B n)).site)
      (fun n => (A n).saving P T) (fun n => width (A n) (B n)) :=
  SlowIntervals.no_slow hs hκ hK h.later (enclosed h.bounds.choose_spec) ht

theorem trace :
    (∀ d, Trace.SmallTail (U:Filter ℕ) (fun n => inputs (A n).Λ)
      (fun n => (A n).saving P (Panels.radius P))
      (Trace.traced A (fun n => (path (B n)).site) d)) ∧
      (0,0) ∈ Hull.attainable (U:Filter ℕ) A P :=
  SlowIntervals.later_trace hs hκ hK h.later (enclosed h.bounds.choose_spec)

theorem price_limit (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ n in (U:Filter ℕ), ∀ᶠ N : ℕ in atTop,
      (inputs (A n).Λ).real {ω | ε*N < |Panels.payment (A n) ((path (B n)).site ω) N ω|} ≤ η := by
  obtain ⟨_,he⟩ := h.later.usable
  have hl := Panels.long_price hs hκ hK Hull.zero_support (fun n _ => (path (B n)).site)
    he ((h.trace hs hκ hK).1 (4*J)) hε (half_pos hη)
  filter_upwards [hl,h.later.price ε hε _ (half_pos hη)] with n hn hn'
  filter_upwards [hn,hn'] with N hN hN'
  apply le_trans _ ((measureReal_union_le _ _).trans ((add_le_add hN hN').trans_eq (add_halves η)))
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hω
  simp only [mem_union,mem_ofPred_eq,zero_mul,sub_zero] at hω ⊢
  rcases lt_abs.mp hω with h|h
  · exact Or.inr h
  exact Or.inl (by linarith only [h])

end Periods

end
end KPZ.Later
