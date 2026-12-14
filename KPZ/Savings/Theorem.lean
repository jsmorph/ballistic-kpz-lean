module

public import KPZ.Savings.Swept

@[expose] public section

namespace KPZ.Savings

open Penalty Comparison Junction KPZ.Lattice
noncomputable section

open Filter MeasureTheory
open scoped NNReal

variable {J P T : ℕ}

theorem saving_list_eventual (a : Setup) (hs : Spacing J P) (ht : 0 < T)
    (z : Point) (b : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂Road.inputs a.Λ, ∀ᶠ L in atTop,
      bestList z L b (fun y => a.saving P T y ω) ≤
        (4*b*((2*savingRadius P T:ℕ)+1:ℝ)^2*savingListBound J P T+ε)*(L+1) := by
  obtain ⟨B,_,hb⟩ := a.saving_bounded T
  have hn (x ω) := a.saving_nonneg P T x ω
  have hm := a.saving_measurable P T
  have hh (x ω) : a.saving P T x ω ∈ Set.Icc 0 B := ⟨hn x ω,hb _ _ _⟩
  apply (a.saving_range P T).eventual_lists hm hh (savingListBound_pos J P T).le _ hε b
  intro i n
  obtain ⟨hi,he⟩ := a.saving_list hs ht z n 1
  rw [Nat.cast_one,one_mul] at he
  apply le_trans _ he
  apply integral_mono ((classWeight_memLp hm hh i z n).integrable (by norm_num)) hi
  intro ω
  apply maximum_le
  exact fun _ _ h => sum_le_list h (fun _ => hn _ ω)

/-- The two coordinate systems of Lemma 9.3 correspond to `false` with zero
shift and `true` with a linear shift.  The constants also cover Lipschitz
shifts with a common bound. -/
theorem compression (hs : Spacing J P) (ht : 0 < T) (b : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F τ : ℝ, 1 ≤ F → 0 ≤ τ → ∀ H : ℝ≥0, ∃ D : ℝ, 0 ≤ D ∧
    ∀ (a : Setup) (g : ℝ → ℝ), LipschitzWith H g → ∀ (c : Bool) (z : Point)
      (p : Corner) (A : ℝ), 0 < A →
      (∀ (L : ℕ) (u v : ℝ), 0 ≤ u → 0 ≤ v →
        Integrable (fun ω => swept (coords c g) τ p u v z L b
          (fun y => Lattice.high A (a.saving P T y ω))) (Road.inputs a.Λ) ∧
        (∫ ω, swept (coords c g) τ p u v z L b
          (fun y => Lattice.high A (a.saving P T y ω)) ∂Road.inputs a.Λ) ≤
            C*(F*u+v/F) + D*(1+(L+1)/A)) ∧
      (∀ᵐ ω ∂Road.inputs a.Λ, ∀ᶠ L : ℕ in atTop, ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
        swept (coords c g) τ p u v z L b (fun y => Lattice.high A (a.saving P T y ω)) ≤
          C*(F*u+v/F) + D*(1+(L+1)/A)) := by
  let R := 2*savingRadius P T
  let K := gridBound J P T
  let M := savingBound J P T
  have hk : 0 < K := gridBound_pos _ _ _
  have hf := factor_nonneg R b
  refine ⟨leading R b K,by unfold leading; positivity,?_⟩
  intro F τ hF hτ H
  have hp := padding_pos ⌊F⌋₊ hτ
  have hc := collisionRate_nonneg (clearance ⌊F⌋₊ τ H) M
  refine ⟨lowerOrder R b ⌊F⌋₊ τ H K M,by unfold lowerOrder; positivity,?_⟩
  intro a g hg c z p A hA
  obtain ⟨B,h⟩ := saving_grid a hs ht
  have hm := a.saving_measurable P T
  have hn := a.saving_nonneg P T
  exact ⟨fun L _ _ hu hv => compression_mean R h hm hn hF hτ hg hA hu hv c p z L b,
    compression_eventual R h hn hF hτ hg hA c p z b⟩

end
end KPZ.Savings
