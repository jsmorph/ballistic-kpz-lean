module

public import KPZ.Comparison.Motion.Iterate

@[expose] public section

namespace KPZ.Comparison.Motion

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals Endpoint Shape

variable {q r z x y p v w b α ε η δ D M A H C R K L U E B P F G : ℝ} {t h T n s : ℝ≥0}
  {i j k o : ℤ} {ω : Slice} {ρ : Timeline} {S : Set ℝ} {a d e f g u : ℝ}
  {V : Set ℝ} {s₀ t₀ Δ : ℝ} {X Y : ℤ}
  {κ : ℝ≥0} {m : ℕ}

theorem expand_bound (ha : AngularContraction) (hs : Step q B κ ε)
    (hw : ∀ᶠ t : ℝ≥0 in atTop, B*angularWidth (κ*t) ≤ angularWidth t)
    (hA : 1 ≤ A) (hC : 1 ≤ C) (hp : 1 ≤ p) (hl : Radial q L) (hL : 1 ≤ L) :
    ∃ F δ : ℝ, 1 ≤ F ∧ 0 < δ ∧ ∃ T : ℝ≥0, 1 < T ∧
      ∀ {S : Set ℝ} {n : ℝ≥0} {r : ℝ} {ρ : Timeline} {a d e f : ℝ} {i o j k : ℤ} {Δ : ℝ},
        Stable S κ → Region q ε A C p H S n r ρ → Problem S n A a d i o ρ →
        Portion S a d e f i o j k Δ ρ → Allowance n (duration e f) r Δ →
        T ≤ duration e f → bracket n (duration e f) r ≤ (duration e f:ℝ)^δ →
        |(k:ℝ)-j| ≤ F*bracket n (duration e f) r^p*spatialWidth (duration e f) := by
  let F := max (L*(1+4*(3*C*κ+1))) ((H+H)*(A*(2*κ)))
  have h₀ : L*(1+4*(3*C*κ+1)) ≤ F := le_max_left _ _
  have h₁ : (H+H)*(A*(2*κ)) ≤ F := le_max_right _ _
  have hc := zero_lt_one.trans_le hC
  have hF := (one_le_mul_of_one_le_of_one_le hL
    (le_add_of_nonneg_right (by positivity : 0 ≤ 4*(3*C*κ+1)))).trans h₀
  have hF' := zero_lt_one.trans_le hF
  have hB := zero_lt_two.trans_le hs.factor
  have hq := hs.cone.pos
  obtain ⟨δ,hδ,h₂⟩ := ha.cone (by positivity : 0 < B*F/q) (zero_le_one.trans hp)
  obtain ⟨T,h₃⟩ := eventually_atTop.mp ((eventually_gt_atTop 1).and (hw.and h₂))
  refine ⟨F,δ,hF,hδ,T,(h₃ T le_rfl).1,?_⟩
  intro S n r ρ a d e f i o j k Δ hS h hv hx hΔ ht hr
  have h₄ := (h₃ _ ht).1.le
  have h₅ := h.tail.trans (bracket_ge n (duration e f) r)
  have h₆ (s : ℝ≥0) (hs : duration e f ≤ s) :
      B*(F*bracket n (duration e f) r^p)*angularWidth s ≤ q := by
    have h₇ := (h₃ _ (ht.trans hs)).2.2 _ h₅
      (hr.trans (rpow_le_rpow (duration e f).coe_nonneg hs hδ.le))
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_one hq] at h₇
    linarith only [h₇]
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt ((d-a)/(f-e)) (by norm_num : (1:ℝ)<2)
  exact iterate hs h hv hA hS hl hL h₀ h₁ (fun _ hu => (h₃ _ (ht.trans hu)).2.1)
    h₆ h₄ hx le_rfl hΔ le_rfl ((div_le_iff₀ (sub_pos.mpr hx.time)).mp hm.le)

theorem short_bill (h : Region q ε A C p H S n r ρ) (hq : Cone q) (he : ε ≤ 1/2)
    (hs : Slab S n e f) (hi : Near n (H*r^p) j)
    (hx : reaches false (ρ (e,f)) j k)
    (hG : p ≤ G) (hu : (spanScale e f:ℝ) ≤ D*bracket n (spanScale e f) r^G) :
    bill q (spanScale e f) ((k:ℝ)-j) ≤
      2*(speed*D+C)*bracket n (spanScale e f) r^G*beta (spanScale e f) := by
  let t := spanScale e f
  let R := bracket n t r
  have hr : 1 ≤ R := h.tail.trans (bracket_ge _ _ _)
  have hv : (duration e f:ℝ) ≤ t := NNReal.coe_le_coe.mpr (le_max_right _ _)
  have h₀ := (h.bound (k := k) hs (Or.inl hi)).lower hx
  have h₁ := hq.bill_decreasing (NNReal.coe_pos.mpr hs.duration_pos) hv ((k:ℝ)-j)
  have h₂ := hq.bill_nonneg (duration e f).coe_nonneg ((k:ℝ)-j)
  have h₃ := mul_le_mul_of_nonneg_right he h₂
  have h₄ := (passage_le hs.time.le j k ρ).trans
    (mul_le_mul_of_nonneg_left ((span hs.time.le).symm.le.trans (hv.trans hu)) speed_pos.le)
  have h₅ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hr hG) (zero_le_one.trans h.constant)) (beta_pos t).le
  have h₆ := le_mul_of_one_le_right
    (mul_nonneg speed_pos.le (t.coe_nonneg.trans hu)) (beta_one_le t)
  unfold passage at h₄
  unfold costScale at h₀
  change bill q t _ ≤ 2*(speed*D+C)*R^G*beta t
  change _ ≤ speed*(D*R^G) at h₄
  change speed*(D*R^G) ≤ speed*(D*R^G)*beta t at h₆
  change _ ≤ _+C*(R^p*beta t) at h₀
  linarith only [h₀,h₁,h₃,h₄,h₅,h₆]

end
end KPZ.Comparison.Motion
