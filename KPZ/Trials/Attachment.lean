module

public import KPZ.Activation.Savings
public import KPZ.Junction.Budget
public import KPZ.Tests.Travel

@[expose] public section

namespace KPZ.Trials

open MeasureTheory Filter Set Penalty Road Local Junction Tests Activation
open scoped Classical
noncomputable section

variable {c : Setup} {J P T D R r t k m : ℕ} {ω : Inputs} {x y z : Point} {a b u v : ℝ}

def pad (P T : ℕ) := T + 4*(savingRadius P T + P + 1)

theorem pad_large (P T : ℕ) : nodeRadius P + savingRadius P T < pad P T := by
  unfold pad savingRadius
  omega

theorem pad_wide (P T : ℕ) : 3*P+2 ≤ pad P T := by unfold pad; omega

def expensive (c : Setup) (P D r : ℕ) (x : Point) : Set Inputs :=
  {ω | (r:ℝ)/4 ≤ c.localBudget P D x ω}

theorem expensive_event (c : Setup) (P D r : ℕ) (x : Point) :
    Event (box c.f (c.base x) (D+Junction.radius P)) (expensive c P D r x) :=
  ⟨measurableSet_le measurable_const (c.localBudget_measurable P D x),
    (c.localBudget_uses P D x).comp (fun v => (r:ℝ)/4 ≤ v)⟩

def attachmentBound (P D : ℕ) := budgetBound P D * 4^32

theorem expensive_rare (c : Setup) (P D : ℕ) (hr : 0 < r) (x : Point) :
    (inputs c.Λ).real (expensive c P D r x) ≤ attachmentBound P D / (r:ℝ)^12 := by
  have h := c.localBudget_tail P D x (by positivity : 0 < (r:ℝ)/4)
  have hp := budgetBound_pos P D
  apply h.trans
  rw [div_pow,div_div_eq_mul_div]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ (by exact_mod_cast hr : (1:ℝ) ≤ r) (by decide : 12 ≤ 32))

theorem attach (hs : Spacing J P) (hr : 0 < r) (hd : pad P T ≤ D)
    (hh : (r:ℝ) ≤ c.saving P T x ω) (he : ω ∉ expensive c P D r x) :
    Travel c P ω (past D x) (future D x) (-((r:ℝ)/2)) (c.square x (2*D)) := by
  have ht : 3*P+2 ≤ D := (pad_wide P T).trans hd
  have hl : T+J ≤ D := by
    have := hs.wide
    unfold pad at hd
    omega
  have h₁ : Slow J (past D x) (past T x) := by
    simp [Slow,past]; omega
  have h₂ : Slow J (future T x) (future D x) := by
    simp [Slow,future]; omega
  have ha := Travel.of_linked (c.in_square hs ht (Cone.refl _) (by simp [Cone,past,future]; omega)
    h₁ ω)
  have hb := Travel.of_linked (c.in_square hs ht (by simp [Cone,past,future]; omega) (Cone.refl _)
    h₂ ω)
  have hp := Nat.cast_pos (α := ℝ) |>.mpr hr
  have h₃ : Travel c P ω (past T x) (future T x) (-(r:ℝ)) (c.square x (2*D)) := by
    obtain ⟨p,hp,hv⟩ := c.savingAt_positive (hp.trans_le hh)
    exact ⟨_,p,hp,neg_le_neg hh,fun z hz =>
      Setup.square_mono (by omega : 2*T ≤ 2*D) (hv z hz)⟩
  have hx := lt_of_not_ge (show ¬ (r:ℝ)/4 ≤ c.localBudget P D x ω from he)
  exact ((ha.append h₃).append hb).mono (by linarith only [hx]) (Subset.refl _)

end
end KPZ.Trials
