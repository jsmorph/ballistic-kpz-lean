module

public import KPZ.Fields.BandPower
public import KPZ.Fields.Regularity
public import KPZ.Separation.Power

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

namespace Contact
open Separation Real

variable {a : PriceScales} {α b c C D H : ℝ} {i J : ℕ} {w : ℕ → ℝ} {N : ℕ → ℕ}

/-- The upper road price estimate on a polynomial range of scales. -/
def RoadUpper (a : PriceScales) (α : ℝ) : Prop :=
  ∃ H : ℝ, 0 < H ∧ ∀ᶠ i : ℕ in atTop, ∀ w N X, LeastPrices a (penalty i) w N X →
    ∀ j, i ≤ j → j ≤ i+i → budget a N (index a α j) ≤ H*amplitude α j

/-- Lower bound from a contact followed by a fixed decrease in angular width. -/
def RoadLower (a : PriceScales) (α : ℝ) : Prop :=
  ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧ ∀ m : ℕ, 0 < m →
    ∃ (c : ℝ) (J : ℕ), 0 < c ∧ ∀ᶠ i : ℕ in atTop, Touch α i →
      angle α (i+m) ≤ γ*angle α i → ∀ w N X, LeastPrices a (penalty i) w N X →
      ∀ k, index a α i + J ≤ k → k ≤ index a α (i+i) →
        c*amplitude α i*√(angle α i / w (k+1)) ≤ budget a N k

private theorem price_range (hw : Widths (penalty i) a.f w)
    (hc : 0 < c) (ha : w (index a α i+1) ≤ angle α i)
    (hu : budget a N (index a α i) ≤ H*amplitude α i)
    (hl : ∀ k, index a α i + J ≤ k → k ≤ index a α (i+i) →
      c*amplitude α i*√(angle α i / w (k+1)) ≤ budget a N k) :
    ∀ k, index a α i + J ≤ k → k ≤ index a α (i+i) →
      budget a N (index a α i) ≤ max 1 (H/c) * budget a N k := by
  intro k hk hk'
  have ht := (hw.anti (show index a α i+1 ≤ k+1 by omega)).trans ha
  have h₁ := one_le_sqrt.mpr ((one_le_div (hw.pos _)).mpr ht)
  have h₂ := (le_mul_of_one_le_right (mul_pos hc (amplitude_pos α i)).le h₁).trans
    (hl k hk hk')
  apply hu.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left h₂
    (by positivity : 0 ≤ max 1 (H/c)))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp (le_max_right _ _))
    (amplitude_pos _ _).le

private def comparisonFactor (a : PriceScales) (C D R : ℝ) (J : ℕ) :=
  exp (slope a.δ C D * (J*log 2)) / a.f * R^(slope a.δ C D)

private def bandConstant (a : PriceScales) (C D c H : ℝ) (J : ℕ) :=
  min (a.f^J*a.f) (bandFactor (comparisonExponent a C D)
    (comparisonFactor a C D (max 1 (H/c)) J) a.f c H)

theorem band_growth (hα : α ≤ 1/2) (hC : 1 ≤ C) (hD : 0 ≤ D)
    (hd : PriceData a b C D) (hu : RoadUpper a α) (hl : RoadLower a α) :
    BandGrowth α (bandExponent (comparisonExponent a C D)) := by
  obtain ⟨H,hH,hu⟩ := hu
  obtain ⟨γ,hγ,hγ',hl⟩ := hl
  have hf := a.factor
  have hk := comparisonExponent_pos a hC hD
  have ha := index_mono a (by linarith : α ≤ 1)
  refine ⟨γ,hγ,hγ',?_⟩
  intro m hm
  obtain ⟨c,J,hc,hl⟩ := hl m hm
  refine ⟨bandConstant a C D c H J,by unfold bandConstant bandFactor; positivity,?_⟩
  filter_upwards [hu,hl,penalty_limit.eventually hd,price_mesh a hα,
    (price_limit hα).eventually_le_const (a.rate_pos 0)] with i hu hl hp hw hi ht hg n hn
  obtain ⟨w,N,X,h,hp⟩ := hp
  specialize hu w N X h
  specialize hl ht hg w N X h
  have h₁ := (hw w h.toWidths i le_rfl (by omega)).2.2.2.2
  have h₂ := price_range h.toWidths hc h₁ (hu i le_rfl (by omega)) hl
  have h₃ := rate_order hi n
  have h₄ := ha (show i+n ≤ i+i by omega)
  have h₅ := mul_pos (rpow_pos_of_pos (by positivity : 0 < (2:ℝ)^n)
    (bandExponent (comparisonExponent a C D))) (amplitude_pos α i)
  rw [mul_assoc]
  rcases le_or_gt (index a α i + J) (index a α (i+n)) with h₆|h₆
  · apply le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) h₅.le)
    rw [← mul_assoc]
    have hb := road_comparison h.toWidths hp (ha (show i ≤ i+n by omega))
      (le_max_left 1 (H/c)) (J := J) (fun k hk hk' => h₂ _ hk (hk'.trans h₄))
    exact power_bound hk (by unfold comparisonFactor; positivity) hf hc hH (amplitude_pos _ _)
      (amplitude_pos _ _) (angle_pos α i) (h.pos _) (h.pos _) (a.rate_pos _) (a.rate_pos _)
      (by positivity) h₃ hb h₁ ((hl _ h₆ h₄).trans (hu _ (by omega) (by omega)))
  · apply le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) h₅.le)
    rw [← mul_assoc]
    apply short_bound hk hf (amplitude_pos _ _) (a.rate_pos _) (one_le_pow₀ (by norm_num))
      (by positivity) h₃
    rw [← rate_shift]
    exact rate_anti a h₆.le

end Contact

end
end KPZ.Fields
