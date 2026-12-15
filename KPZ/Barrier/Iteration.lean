module

public import KPZ.Barrier.Fresh

@[expose] public section

namespace KPZ.Barrier

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

variable {τ : ℝ≥0} {n k : ℕ} {Z : Zone} {φ : ℤ → ℝ} {a b r p e : ℝ}
  {S U : Set ℤ} {G : Set (Sample n)}

theorem layer (hr : 2*speed ≤ r) (hs : ∀ x ∈ S, φ x ≤ 0)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    (grid τ n).real {ω | Nearby Z φ b r ω ∧ Blocked Z φ U (a+2*r) ω} ≤
      (grid τ n).real {ω | Blocked Z φ U a ω} *
        (grid τ n).real {ω | ¬Success Z ω S U r} := by
  apply exposure τ (fun _ => Z.domain) (revealed Z φ a)
  · intro ω h
    exact h.2.anti (by linarith [speed_pos])
  · intro ω ν hω hν hb he
    exact ⟨blocked_read hω hν hb he,revealed_read hω hν he⟩
  · intro ω ν hω hν h he
    exact fresh_failure hω hν h.1 hr hs ha hab h.2 he

theorem blocked_estimate (hr : 2*speed ≤ r) (hs : ∀ x ∈ S, φ x ≤ 0)
    (hG : ∀ ω ∈ G, Nearby Z φ b r ω) (he : (grid τ n).real Gᶜ ≤ e)
    (hf : (grid τ n).real {ω | ¬Success Z ω S U r} ≤ p)
    (hp : p < 1) (hk : k*(2*r) ≤ b) :
    (grid τ n).real {ω | Blocked Z φ U (k*(2*r)) ω} ≤ p^k + e/(1-p) := by
  have he₀ : 0 ≤ e := measureReal_nonneg.trans he
  have hp₀ : 0 ≤ p := measureReal_nonneg.trans hf
  have h₁ : 0 < 1-p := sub_pos.mpr hp
  have hr₀ : 0 ≤ 2*r := by linarith [speed_pos]
  induction k with
  | zero =>
    rw [pow_zero]
    exact measureReal_le_one.trans (le_add_of_nonneg_right (by positivity))
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hk ⊢
    have hk' := (le_add_of_nonneg_right hr₀).trans hk
    have h := layer (τ := τ) (n := n) (Z := Z) (U := U) hr hs
      (mul_nonneg (Nat.cast_nonneg k) hr₀) hk'
    apply le_trans _ ((measureReal_union_le _ _).trans
      ((add_le_add he (h.trans (mul_le_mul (ih hk') hf measureReal_nonneg
        (by positivity)))).trans_eq ?_))
    · apply measureReal_mono _ (measure_ne_top _ _)
      intro ω hb
      by_cases hg : ω ∈ G
      · exact Or.inr ⟨hG _ hg,hb⟩
      exact Or.inl hg
    rw [pow_succ]
    linarith only [div_mul_cancel₀ e h₁.ne']

/-- The extra cost B includes returning to a source in S. -/
theorem barrier (hr : 2*speed ≤ r) (hs : ∀ x ∈ S, φ x ≤ 0)
    (hG : ∀ ω ∈ G, Nearby Z φ (k*(2*r)) r ω) (he : (grid τ n).real Gᶜ ≤ e)
    (hf : (grid τ n).real {ω | ¬Success Z ω S U r} ≤ p) (hp : p < 1)
    {B : ℝ} (hret : ∀ ω ∈ G, ∀ x ∈ U, Reach Z ω φ n x (k*(2*r)) → Success Z ω S U B) :
    (grid τ n).real {ω | ¬Success Z ω S U B} ≤ p^k + e/(1-p) + e := by
  have h := blocked_estimate (k := k) hr hs hG he hf hp le_rfl
  apply le_trans _ ((measureReal_union_le _ _).trans (add_le_add h he))
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hn
  by_cases hg : ω ∈ G
  · exact Or.inl fun x hx h => hn (hret _ hg x hx h)
  exact Or.inr hg

end
end KPZ.Barrier
