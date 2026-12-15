module

public import KPZ.RoadLower.Windows
public import KPZ.RoadUpper.Weights

@[expose] public section

namespace KPZ.RoadLower

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real PressureBlocks PressureBlocks.Dyad
open scoped Witness

variable {α a b c p q s t u : ℝ} {i j k m n r N R Λ : ℕ}
  {x y z w : ℤ} {D : Box}

open Penalty Road Barrier

variable {h l : ℤ} {Z : Environment} {X : ℤ → ℤ} {B : Block n}

variable {θ C : ℝ} {d e l₀ : ℤ}
open scoped Classical

theorem mark_mean (hc : 0 < c) (hC : 0 ≤ C) (d : ℤ)
    (h₁ : ∀ e : ℤ, expectedWeight Λ n D θ (cell w d) (cell w e) ≤ factor (C-4*c*gap d e))
    (h₂ : ∀ e : ℤ, expectedWeight Λ n D θ (cell w e) Set.univ ≤ factor C) :
    (∫⁻ B, mark Λ θ c w d (sample D B) ∂Penalty.law Λ n) ≤ factor (C+PressureBlocks.mass c+2) := by
  have hm (G : Bits D n → ℝ≥0∞) : Measurable (fun B => G (sample D B)) :=
    (Measurable.of_discrete (f := G)).comp (measurable_sample n D)
  have he (f : ℤ → Bits D n → ℝ≥0∞) (g : ℤ → ℝ) :
      (∫⁻ B, (∑' e, factor (g e)*f e (sample D B)) ∂Penalty.law Λ n) =
        ∑' e, factor (g e)*(∫⁻ B, f e (sample D B) ∂Penalty.law Λ n) := by
    rw [lintegral_tsum (fun e => (hm (fun B => factor (g e)*f e B)).aemeasurable)]
    exact tsum_congr fun e => lintegral_const_mul _ (hm (f e))
  let f (e : ℤ) := weight Λ θ (cell w d) (cell w e) (D := D) (n := n)
  let g (e : ℤ) := weight Λ θ (cell w e) Set.univ (D := D) (n := n)
  let m := C+PressureBlocks.mass c
  have hu : 1 ≤ factor m := by
    simpa using factor_mono (show 0 ≤ m by unfold m; linarith [mass_nonneg c])
  unfold mark
  rw [lintegral_add_left (hm (fun B => 1 + ∑' e, factor (3*c*gap d e)*f e B)),
    lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
    he f (fun e => 3*c*gap d e),he g (fun e => -(c*gap d e))]
  have hh : (factor m + factor m)+factor m ≤ factor (m+2) := by
    rw [show m+2=m+1+1 by ring]
    exact (add_le_add (RoadUpper.double_factor m)
      (factor_mono (by linarith : m ≤ m+1))).trans (RoadUpper.double_factor _)
  refine le_trans (add_le_add (add_le_add hu ?_) ?_) hh
  · apply row_sum d hc
    intro e
    apply (mul_le_mul_right (h₁ e) _).trans
    rw [← factor_add]
    exact factor_mono (by unfold gap; linarith)
  apply row_sum d hc
  intro e
  apply (mul_le_mul_right (h₂ e) _).trans
  rw [← factor_add]
  exact factor_mono (by unfold gap; linarith)


def tailMark (Λ : ℕ) (θ : ℝ) (w d : ℤ) (B : Bits D r) :=
  1 + weight Λ θ (cell w d) Set.univ B

structure PanelBound (Λ m r : ℕ) (w : ℤ) (θ c C : ℝ) : Prop where
  step : 0 < w
  decay : 0 < c
  cost : 1 ≤ C
  full : ∀ D d, (∫⁻ B, mark Λ θ c w d (sample D B) ∂Penalty.law Λ m) ≤ factor C
  last : ∀ D d, (∫⁻ B, tailMark Λ θ w d (sample D B) ∂Penalty.law Λ r) ≤ factor C

theorem panels (A : Setup α) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ᶠ i : ℕ in atTop, ∀ Λ, 0 < Λ →
      |speed-Penalty.v Λ| * 2^i ≤ 1 → ∀ w : ℤ,
      Dyad.radius α i/2 ≤ w → (w:ℝ) ≤ Dyad.radius α i →
      ∀ r : ℕ, r ≤ Dyad.duration i → PanelBound Λ (Dyad.duration i*Λ^10) (r*Λ^10)
        w (4/amplitude α i) c C := by
  obtain ⟨M,d,hM,hd,hm⟩ := A.free_decay (by norm_num : (0:ℝ) < 1/2)
  obtain ⟨K,hK,hk⟩ := A.free_bound Nat.one_pos (by norm_num : (0:ℝ) < 4)
  let C := M+K+3
  have hC : 0 ≤ C := by unfold C; linarith
  have hd' := mass_nonneg (d/2)
  have hc : 1 ≤ C+PressureBlocks.mass (d/2)+2 := by linarith
  refine ⟨_,_,hc,half_pos hd,?_⟩
  filter_upwards [hm,hk,(amplitude_large A.alpha).eventually_ge_atTop (4*speed),
    (amplitude_large A.alpha).eventually_ge_atTop 4]
    with i hm hk hs ha Λ hΛ hv w hw hw' r hr
  have ha' := amplitude_pos α i
  have hθ : 0 < 4/amplitude α i := by positivity
  have hp : 4/amplitude α i*speed ≤ 1 := by
    rwa [div_mul_eq_mul_div,div_le_iff₀ ha',one_mul]
  have he (n : ℕ) (hn : n ≤ Dyad.duration i) :
      4/amplitude α i * |speed-Penalty.v Λ| * n ≤ 1 := by
    have ht := (mul_le_mul_of_nonneg_left (by simpa using (Nat.cast_le (α := ℝ)).mpr hn :
      (n:ℝ) ≤ 2^i) (abs_nonneg (speed-Penalty.v Λ))).trans hv
    rw [mul_assoc]
    exact (mul_le_of_le_one_right hθ.le ht).trans ((div_le_one ha').mpr ha)
  have hl (D : Box) (d : ℤ) (n : ℕ) (hn : n ≤ Dyad.duration i) :
      expectedWeight Λ (n*Λ^10) D (4/amplitude α i) (cell w d) Set.univ ≤ factor C := by
    apply (weight_bound hΛ hθ.le hp (he n hn) _ _ _).trans
    apply (mul_le_mul_right (hk _ (by simpa) D _ Set.univ (.inl (short_cell hw' d))) _).trans
    rw [← factor_add]
    exact factor_mono (by unfold C; linarith)
  refine ⟨Int.cast_pos (R := ℝ) |>.mp ((half_pos (Dyad.radius_pos _ _)).trans_le hw),half_pos hd,
    hc,?_,?_⟩
  · intro D x
    apply mark_mean (half_pos hd) hC x _ (fun e => hl D e _ le_rfl)
    intro y
    apply (weight_bound hΛ hθ.le hp (he _ le_rfl) _ _ _).trans
    apply (mul_le_mul_right (hm w (by linarith) hw' D x y) _).trans
    rw [← factor_add]
    exact factor_mono (by unfold C gap; linarith)
  intro D x
  unfold tailMark
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
  have h₁ : 1 ≤ factor C := by simpa using factor_mono hC
  exact (add_le_add h₁ (hl D x r hr)).trans
    ((RoadUpper.double_factor C).trans (factor_mono (by linarith)))

end
end KPZ.RoadLower
