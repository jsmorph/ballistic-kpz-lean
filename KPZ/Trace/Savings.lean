module

public import KPZ.Trace.Small

@[expose] public section

namespace KPZ.Trace

open MeasureTheory Filter Penalty Junction Road Savings
noncomputable section

variable {J P T r : ℕ} {c : Setup} {δ : ℝ}

theorem saving_regular (c : Setup) (hs : Spacing J P) (ht : 0 < T) :
    Regular (inputs c.Λ) (c.saving P T) (2*savingRadius P T)
      (gridBound J P T) (savingBound J P T) :=
  ⟨c.saving_measurable P T,c.saving_integrable P T,fun y _ hu => c.saving_tail hs ht y hu,
    c.saving_range P T,saving_grid c hs ht⟩

theorem frequent_iff :
    Frequent (inputs c.Λ) (c.saving P T) δ r ↔
      (r:ℝ)^(-2-2*δ) ≤ (inputs c.Λ).real {ω | r ≤ c.saving P T 0 ω} := by
  have e : ((r:ℝ)^(-(1+δ)))^2 = (r:ℝ)^(-2-2*δ) := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    push_cast
    ring_nf
  constructor
  · rintro ⟨y,h⟩
    rwa [← e,c.saving_same P T 0 y]
  intro h
  exact ⟨0,e.le.trans h⟩

theorem savings_small {f : Filter ℕ} {C : ℕ → Setup} {w : ℕ → ℕ → Inputs → List Point}
    {W : ℕ → ℝ} {D b : ℕ} {G : ℝ}
    (hs : Spacing J P) (ht : 0 < T) (hw : ∀ᶠ n in f, 0 < W n)
    (hT : InTube f (fun n => inputs (C n).Λ) w D b G W)
    (hc : Covered f (fun n => inputs (C n).Λ) (fun n => (C n).saving P T) w W) :
    SmallTail f (fun n => inputs (C n).Λ) (fun n => (C n).saving P T) w :=
  hc.small hT hw (savingBound_pos J P T).le
    (Eventually.of_forall fun n => saving_regular (C n) hs ht)

end
end KPZ.Trace
