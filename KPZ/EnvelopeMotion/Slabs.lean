module

public import KPZ.EnvelopeMotion.Shape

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

def ShapeBounds (α : ℝ) :=
  ∀ q ε : ℝ, Cone q → 0 < ε → ε ≤ 1 →
    (∀ M : ℝ, 0 < M → ∃ D p c : ℝ, 1 ≤ D ∧ 1 ≤ p ∧ 0 < c ∧
      ∀ t : ℝ≥0, 1 ≤ t → ∀ r : ℝ, 1 ≤ r → r ≤ √(t:ℝ) → ∀ b : ℤ,
        Except (clocks t) (D*exp (-r))
          (fun ω => Interval α q ε M D p c t r (relabel (Equiv.addRight b) ω))) ∧
    ∀ T : ℝ≥0, 1 ≤ T → ∃ D p : ℝ, 1 ≤ D ∧ 1 ≤ p ∧
      ∀ n : ℝ≥0, 1 ≤ n → ∀ m : ℝ≥0, m ≤ T*n → ∀ (b : ℤ) (s : ℝ),
        ∃ Y : Timeline → ℝ, Measurable Y ∧ Uses m s Y ∧ (∀ ρ, 1 ≤ Y ρ) ∧
          (∀ r : ℝ, process.real {ρ | r < Y ρ} ≤ D*exp (-r)) ∧
          ∀ᵐ ρ ∂process, Pairs α q ε D p m n (Y ρ) (slab m (center b s ρ))

theorem shape_bounds (hc : Comparable α) (ha : 0 ≤ α) (ha' : α ≤ 1) : ShapeBounds α := by
  obtain ⟨L,hs⟩ := scales hc ha ha' 1
  intro q ε hq he he'
  constructor
  · intro M hM
    obtain ⟨C,p,c,hC,hp,hc',h⟩ := RealMotion.fixed hq he he' hM
    have hg := (inflate_ge hs.one hC hp).1
    refine ⟨inflate L C p,p,c,hC.trans hg,hp,hc',?_⟩
    intro t ht r hr hr' b
    exact ((h t ht r hr hr' b).mono (mul_le_mul_of_nonneg_right hg (exp_pos _).le)).imp
      fun _ => interval hs ht hr hC hp
  intro T hT
  obtain ⟨C,p,hC,hp,h⟩ := slabs hq he he' hT
  have hg := (inflate_ge hs.one hC hp).1
  refine ⟨inflate L C p,p,hC.trans hg,hp,?_⟩
  intro n hn m hm b s
  obtain ⟨Y,hY,hu,hy,h₀,h₁⟩ := h n hn m hm b s
  refine ⟨Y,hY,hu,hy,fun r => (h₀ r).trans
    (mul_le_mul_of_nonneg_right hg (exp_pos _).le),?_⟩
  exact h₁.mono fun ρ hρ => pairs hs hn (hy ρ) hC hp hρ

end
end KPZ.EnvelopeMotion
