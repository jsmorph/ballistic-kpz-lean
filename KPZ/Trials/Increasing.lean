module

public import KPZ.Trials.Conditional
public import KPZ.Activation.Harris

@[expose] public section

namespace KPZ.Trials

open MeasureTheory Filter Set Penalty Road Local Junction Tests Activation
open scoped Classical
noncomputable section

variable {c : Setup} {J P T D R r t k m : ℕ} {ω : Inputs} {x y z : Point} {a b u v : ℝ}

variable {F : Filter ℕ} {C : ℕ → Setup} {p : ℝ}
variable {w : Fin k → Point} {H : ℕ}
variable {j : ℤ} {ε s s' : ℝ}

theorem first_outside (c : Setup) (ht : 4*nodeRadius P < t) (H : ℕ) :
    box c.f (c.base 0) (nodeRadius P) ⊆ (middle c t H)ᶜ := by
  intro p hp h
  have hl := h.2.1
  have hu := (abs_le.mp hp.1).2
  rw [c.base_zero,Prod.fst_zero,sub_zero] at hu
  have h₁ := mul_lt_mul_of_pos_right (Int.ofNat_lt.mpr ht) (Int.ofNat_lt.mpr c.layers)
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc] at h₁
  omega

theorem last_outside (c : Setup) (ht : 4*nodeRadius P < t) (H : ℕ) (j : ℤ) :
    box c.f (c.base (finish t j)) (nodeRadius P) ⊆ (middle c t H)ᶜ := by
  intro p hp h
  have hu := h.2.2
  have hl := (abs_le.mp hp.1).1
  simp only [Setup.base,finish] at hl
  have h₁ := mul_lt_mul_of_pos_right (Int.ofNat_lt.mpr ht) (Int.ofNat_lt.mpr c.layers)
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc] at h₁
  omega

theorem cheap_event (c : Setup) (P : ℕ) (hj : |j| ≤ (R:ℤ)*t) (u : ℝ) :
    Event (Tests.region c P t R) (cheap c P (R*t) (finish t j) u) := by
  refine ⟨measurableSet_setOfPred.mpr (Realize.measurable_travel _ _ _ _ _ _),
    (Realize.travel_uses _ _ _ _ _ _).mono ?_⟩
  rintro p ⟨ht,(h|h)|⟨x,hx,rfl⟩⟩
  · exact initial_region h
  · exact final_region hj h
  exact ⟨ht,box_mono c.drift.le (by omega) (Setup.square_cell hx)⟩

theorem environment_le {ω η : Inputs} {i : Point} (he : ∀ j, j ≠ i → Agree ω η j)
    (hb : bit i ω ≤ bit i η) : ω.1 ≤ η.1 := by
  intro j x
  by_cases h : (j,x) = i
  · subst i
    exact hb
  exact (he (j,x) h).1.le

theorem cheap_mono {η : Inputs} (ht : 4*nodeRadius P < t) (h : ω.1 ≤ η.1)
    (he : ∀ p ∈ (middle c t H)ᶜ, Agree ω η p)
    (hc : ω ∈ cheap c P H (finish t j) u) : η ∈ cheap c P H (finish t j) u := by
  have h₁ := (c.junction_uses P 0).mono (first_outside c ht H) ω η he
  have h₂ := (c.junction_uses P (finish t j)).mono (last_outside c ht H j) ω η he
  have hn : c.node P 0 ω = c.node P 0 η := congrArg Marked.point h₁
  obtain ⟨q,p,⟨a,hw,hq⟩,hu,hs⟩ := hc
  obtain ⟨a',ha',hw'⟩ := hw.mono h
  change Travel c P η 0 (finish t j) u (c.square 0 H)
  rw [Travel,← h₁,← h₂,← hn]
  refine ⟨_,p,⟨a',hw',rfl⟩,le_trans ?_ (hq.le.trans hu),hs⟩
  unfold Setup.cost Setup.corrected charge
  exact add_le_add_left (sub_le_sub
    (div_le_div_of_nonneg_right (sub_le_sub_left ha' _) c.positive.le) le_rfl) _

theorem cheap_increasing (c : Setup) (ht : 4*nodeRadius P < t) (H : ℕ) (j : ℤ) (u : ℝ) :
    Increasing (middle c t H) (ind (cheap c P H (finish t j) u)) := by
  intro i hi ω η he hb
  rw [ind_eq,ind_eq]
  split
  next h =>
    simp [cheap_mono ht (environment_le he hb) (fun p hp => he p
      (by rintro rfl; exact hp hi)) h]
  split <;> norm_num

end
end KPZ.Trials
