module

public import KPZ.EnvelopeMotion.Constants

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

structure Estimates (α : ℝ) (T : ℝ≥0) (δ C : ℝ) (n : ℝ≥0) (r : ℝ) (ρ : Timeline) : Prop where
  localize : ∀ {a d u : ℝ} {i o j : ℤ}, Endpoints α T δ n a d i o ρ →
    Route a u i j ρ → Route u d j o ρ →
    passage a u i j ρ + passage u d j o ρ ≤ passage a d i o ρ + realScale α n →
    |(j:ℝ)| ≤ C*r^C*realSpan α n
  portion : ∀ {a d e f : ℝ} {i o j k : ℤ} {y Δ : ℝ}, Endpoints α T δ n a d i o ρ →
    Piece a d e f i o j k y Δ ρ → Δ ≤ realScale α n → Δ ≤ realScale α (spanScale e f) →
    |(k:ℝ)-j| ≤ C*bracket n (spanScale e f) r^C*realSpan α (spanScale e f) ∧
    |y| ≤ C*bracket n (spanScale e f) r^C*realScale α (spanScale e f)
  perturb : ∀ {a d a' d' : ℝ} {i o i' o' : ℤ} {h : ℝ≥0}, 1 ≤ h →
    Domain α T δ n a d i → Site α T n o → Domain α T δ n a' d' i' → Site α T n o' →
    |a'-a| ≤ h → |d'-d| ≤ h → |(i':ℝ)-i| ≤ realSpan α h → |(o':ℝ)-o| ≤ realSpan α h →
    |passage a' d' i' o' ρ - passage a d i o ρ| ≤ C*bracket n h r^C*realScale α h

theorem estimates (s : Scales α T L) (hd : 0 < δ) (hn : 1 ≤ n) (hr : 1 ≤ r)
    (hC : 1 ≤ C) (g : Dominates L C D)
    (hc : Control (size L δ) C (L*n) (L*r) ρ) : Estimates α T δ D n r ρ := by
  have h₀ := zero_lt_one.trans_le (s.tail hr)
  have hl : 0 < L := zero_lt_one.trans_le s.one
  constructor
  · intro a d u i o j h hv hw hh
    have h₁ := (hc.localized (h.problem s hd hn)).2.2 u (Set.mem_univ _) j hv hw
      (by linarith only [hh,s.large n hn,beta_pos (L*n)])
    exact h₁.trans (g.apply hr h₀.le (by nlinarith only [h₀])
      (spatialWidth_pos (mul_pos hl (zero_lt_one.trans_le hn))).le (s.scale hn).2)
  · intro a d e f i o j k y Δ h hb hΔ hΔ'
    have ht := spanScale_one e f
    have ht' := zero_lt_one.trans_le ht
    have h₁ := h.problem s hd hn
    have hu := s.allowance hn ht hr hΔ hΔ'
    have h₂ := Moving.cost hc.move h₁ hb.portion hu hb.minimum hb.budget hc.coherent (s.tail hr) hC
    have h₃ := (hc.move h₁ hb.portion hu).1
    have hr' := hr.trans (bracket_ge n (spanScale e f) r)
    have hr'' := h₀.le.trans (bracket_ge (L*n) (spanScale e f) (L*r))
    have hw := (spatialWidth_mono ht' (le_mul_of_one_le_left ht'.le s.one)).trans (s.scale ht).2
    have hv := (beta_mono ht' (le_mul_of_one_le_left ht'.le s.one)).trans (s.scale ht).1
    exact ⟨h₃.trans (g.apply hr' hr'' (s.shift _ _ hr) (spatialWidth_pos ht').le hw),
      h₂.trans (g hr' hr'' (s.shift _ _ hr) (beta_pos _).le hv)⟩
  · intro a d a' d' i o i' o' h hh hv ho hw ho' ha hd' hi hj
    have ht := le_mul_of_one_le_left (zero_le_one.trans hh) s.one
    have ht' := NNReal.coe_le_coe.mpr ht
    have h₁ := hc.perturb (hh.trans ht)
      ⟨hv.fixed s hd hn ho,hw.fixed s hd hn ho',ha.trans ht',hd'.trans ht',
        hi.trans (s.long h hh),hj.trans (s.long h hh)⟩
    apply h₁.trans
    exact g.apply (hr.trans (bracket_ge _ _ _)) (h₀.le.trans (bracket_ge _ _ _))
      ((bracket_mono (zero_lt_one.trans_le hh) ht _ _).trans (s.shift _ _ hr))
      (beta_pos _).le (s.scale hh).1

end
end KPZ.EnvelopeMotion
