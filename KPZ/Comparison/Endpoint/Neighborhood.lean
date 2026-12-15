module

public import KPZ.Comparison.Endpoint.Duration

@[expose] public section

namespace KPZ.Comparison.Endpoint

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals

variable {b : Bool} {M T t u : ℝ≥0} {x y z : ℤ} {ω η ξ : Slice}
  {A C D H P α c E F G a p q δ r : ℝ}
  {h v S T' : ℝ≥0} {a' R L : ℝ} {x' : ℤ} {ρ : Timeline}

theorem Inside.mono (h : Inside b t x R E ω) (ht : 0 < t) (hD : D ≤ R) (he : E ≤ F) :
    Inside b t x D F ω := by
  intro y hy
  obtain ⟨h₁,h₂⟩ := h y (hy.trans (mul_le_mul_of_nonneg_right hD (spatialWidth_pos ht).le))
  exact ⟨h₁,h₂.trans he⟩

theorem Hypotheses.near (h : Hypotheses) (hD : 1 ≤ D) (C : ℝ) (hp : 0 < p) :
    ∃ H P δ : ℝ, C ≤ H ∧ p ≤ P ∧ 0 < δ ∧ ∀ᶠ t : ℝ≥0 in atTop,
      ∀ r : ℝ, 1 ≤ r → r ≤ (t:ℝ)^δ → ∀ (b : Bool) (x : ℤ),
        Except (clocks t) (H*exp (-r))
          (Inside b t x (max D (2*(C*r^p)+1)) (H*r^P*beta t)) := by
  obtain ⟨B,q,δ,hB,_,hδ,hb⟩ := h.compact (hD.trans (le_max_left D (2*C+1))) hp.le
  refine ⟨max C B,max p q,δ,le_max_left _ _,le_max_left _ _,hδ,?_⟩
  filter_upwards [hb,eventually_gt_atTop 0] with t hb ht r hr hr' b x
  have h₁ : max D (2*(C*r^p)+1) ≤ max D (2*C+1)*r^p := by
    have h₀ := one_le_rpow hr hp.le
    apply max_le
    · exact (le_max_left _ _).trans (le_mul_of_one_le_right
        (zero_le_one.trans (hD.trans (le_max_left _ _))) h₀)
    linarith only [h₀,mul_le_mul_of_nonneg_right (le_max_right D (2*C+1)) (zero_le_one.trans h₀)]
  apply ((inside (hb r hr hr' b) ht x h₁).mono
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le)).imp
  exact fun _ hw => hw.mono ht le_rfl (mul_le_mul_of_nonneg_right
    (power_mono hr hB.le (le_max_right _ _) (le_max_right _ _)) (beta_pos t).le)

theorem Hypotheses.nearby (h : Hypotheses) (hD : 1 ≤ D) :
    ∃ C p H P δ : ℝ, 1 ≤ C ∧ 0 < p ∧ C ≤ H ∧ p ≤ P ∧ 0 < δ ∧
      (∀ t : ℝ≥0, ∀ r : ℝ, 1 ≤ r → ∀ (b : Bool) (x : ℤ),
        Except (clocks t) (H*exp (-r)) (fun ω => ∀ y : ℤ,
          |(y : ℝ)-x| ≤ D*spatialWidth t → |cost b t ω x y| ≤ H*r^P*beta t)) ∧
      (∀ T t : ℝ≥0, 1 ≤ t → t ≤ T → ∀ r : ℝ, 1 ≤ r →
        ∀ x z : ℤ, |(z:ℝ)-x| ≤ D*spatialWidth T → ∀ (b : Bool) (a : ℝ),
          Except process (H*exp (-r)) (Motion b a T t x z (C*r^p))) ∧
      (∀ᶠ t : ℝ≥0 in atTop, ∀ r : ℝ, 1 ≤ r → r ≤ (t:ℝ)^δ → ∀ (b : Bool) (x : ℤ),
        Except (clocks t) (H*exp (-r))
          (Inside b t x (max D (2*(C*r^p)+1)) (H*r^P*beta t))) := by
  obtain ⟨C,p,hC,hp,hm⟩ := h.motion hD
  obtain ⟨A,q,hA,_,ha⟩ := h.absolute hD
  obtain ⟨B,d,δ,hB,hd,hδ,hn⟩ := h.near hD C hp
  let H := max A B
  let P := max q d
  have hH : C ≤ H := hB.trans (le_max_right _ _)
  refine ⟨C,p,H,P,δ,hC,hp,hH,hd.trans (le_max_right _ _),hδ,?_,?_,?_⟩
  · intro t r hr b x
    apply ((ha t r hr b x).mono (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)).imp
    exact fun _ hw y hy => (hw y hy).trans (mul_le_mul_of_nonneg_right
      (power_mono hr hA.le (le_max_left _ _) (le_max_left _ _)) (beta_pos _).le)
  · intro T t ht ht' r hr x z hz b a
    exact (hm T t ht ht' r hr x z hz b a).mono (mul_le_mul_of_nonneg_right hH (exp_pos _).le)
  filter_upwards [hn,eventually_gt_atTop 0] with t hn ht r hr hr' b x
  apply ((hn r hr hr' b x).mono (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le)).imp
  exact fun _ hw => hw.mono ht le_rfl (mul_le_mul_of_nonneg_right
    (power_mono hr (zero_le_one.trans (hC.trans hB)) (le_max_right _ _) (le_max_right _ _))
    (beta_pos _).le)

end
end KPZ.Comparison.Endpoint
