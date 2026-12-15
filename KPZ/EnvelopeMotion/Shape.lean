module

public import KPZ.EnvelopeMotion.Weight

@[expose] public section

namespace KPZ.EnvelopeMotion

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Intervals Calibration Fields Comparison.Endpoint Comparison.Shape Comparison.Motion
open RealMotion Fields.Contact

variable {a b c d e u v r z x y q p ε η δ A B M D H C R : ℝ} {t h n : ℝ≥0}
  {i j k o : ℤ} {ω : Slice} {ρ : Timeline} {S : Set ℝ}

variable {α f Δ K : ℝ} {T L : ℝ≥0}

variable {m : ℝ≥0}

def Interval (α q ε M C p c : ℝ) (t : ℝ≥0) (r : ℝ) (ω : Slice) :=
  ∀ i o : ℤ, |(i:ℝ)| ≤ M*t → |(o:ℝ)| ≤ M*t →
    (|(o:ℝ)-i| ≤ q*t → passageScore i o ω ≠ ⊥ ∧
      ∀ k : ℤ, k = i ∨ k = o → |Q0 t i o ω - shapeCost t i o| ≤
        ε*shapeCost t i o + C*weight α t k r^p*beta t) ∧
    (q*t < |(o:ℝ)-i| → passageScore i o ω ≠ ⊥ →
      c*((t:ℝ)+|(o:ℝ)-i|) ≤ Q0 t i o ω)

def Pairs (α q ε C p : ℝ) (m n : ℝ≥0) (r : ℝ) (ρ : Timeline) :=
  ∀ {a d : ℝ}, -(m:ℝ) ≤ a → a < d → d ≤ m →
    ∀ i o : ℤ, ∀ k : ℤ, k = i ∨ k = o →
      let t := spanScale a d
      let U := weight α n k (bracket n t r)
      Estimate q ε (duration a d) (C*U) (C*U^p*realScale α t) i o (ρ (a,d))

theorem interval (s : Scales α T L) (ht : 1 ≤ t) (hr : 1 ≤ r) (hC : 1 ≤ C) (hp : 1 ≤ p)
    (h : Fixed q ε M C p c t r ω) : Interval α q ε M (inflate L C p) p c t r ω := by
  intro i o hi ho
  obtain ⟨h₀,h₁⟩ := h i o hi ho
  refine ⟨fun hz => ⟨(h₀ hz).1,?_⟩,h₁⟩
  intro k hk
  have hw := spatialWidth_pos (zero_lt_one.trans_le ht)
  have hv : 0 ≤ localWeight t r k :=
    add_nonneg (zero_le_one.trans hr) (log_two_add (by positivity))
  exact ((h₀ hz).2 k hk).trans (add_le_add le_rfl (inflate_mono s.one hC hp hv
    (s.weight ht hr k).1 (beta_pos _).le (by linarith only [beta_pos t])))

theorem pairs (s : Scales α T L) (hn : 1 ≤ n) (hr : 1 ≤ r) (hC : 1 ≤ C) (hp : 1 ≤ p)
    (h : AllPairs q ε C p m n r ρ) : Pairs α q ε (inflate L C p) p m n r ρ := by
  intro a d ha had hd i o k hk
  let t := spanScale a d
  let U := weight α n k (bracket n t r)
  have hn' := zero_lt_one.trans_le hn
  have hv := s.weight hn (hr.trans (bracket_ge n t r)) k
  have hh : 0 ≤ U := (zero_le_one.trans hr).trans ((bracket_ge n t r).trans hv.2)
  have hw := (zero_le_one.trans hr).trans (weight_ge hn' t k r)
  have hb := h ha had hd i o (Comparison.Shape.weight n t k r)
    (hk.imp (fun he => by rw [he]) (fun he => by rw [he]))
  apply hb.mono
  · calc
      _ ≤ C*(L*U) := mul_le_mul_of_nonneg_left hv.1 (zero_le_one.trans hC)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (inflate_ge s.one hC hp).2 hh
  exact inflate_mono s.one hC hp hw hv.1 (beta_pos _).le (s.small _ (spanScale_one _ _))

end
end KPZ.EnvelopeMotion
