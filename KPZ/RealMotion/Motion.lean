module

public import KPZ.RealMotion.Region
public import KPZ.Comparison.Perturb.Theorem

@[expose] public section

namespace KPZ.RealMotion

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Intervals Calibration Fields Comparison.Endpoint Comparison.Shape Comparison.Motion

variable {a b c d e u v r z x y q p ε η δ A B M D H C R : ℝ} {t h n : ℝ≥0}
  {i j k o : ℤ} {ω : Slice} {ρ : Timeline} {S : Set ℝ}

open Comparison.Perturb

/-- On one clock history, every real cut works for localization, portion
bounds and simultaneous endpoint perturbations. -/
structure Control (A C : ℝ) (n : ℝ≥0) (r : ℝ) (ρ : Timeline) : Prop where
  coherent : Coherent Set.univ ρ
  localized : Localized Set.univ n A (C*r^C) ρ
  move : Moving A C C Set.univ n r ρ
  perturb : Perturbed A C C Set.univ n r ρ

/-- Lemmas 19.3 and 19.5 on the slab [−n,n]. -/
theorem motion (hA : 1 ≤ A) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ n : ℝ≥0, 1 ≤ n → ∀ r : ℝ, 1 ≤ r →
      Except process (K*exp (-r)) (fun ρ => Control A K n r (slab n ρ)) := by
  have h := Range.estimates
  have hq : Cone (1/2) := ⟨by norm_num,by norm_num⟩
  obtain ⟨J,ε,κ,hs,hw⟩ := choose_step h.angle h.loss hq
  obtain ⟨C,p,H,hC,hp,hH,hh⟩ := region_all hq le_rfl hs.pos (by linarith only [hs.small]) hA
  obtain ⟨D,G,hD,hG,hm⟩ := moving (H := H) h hs le_rfl hw hA hC hp
  obtain ⟨B,F,hB,hF,hu⟩ := prepare (H := H) h hq le_rfl (by linarith only [hs.small])
    hA hC hp (hC.trans hD) (zero_le_one.trans (hp.trans hG))
  let K := max (max D G) (max H (max (20*A*B^2) (F*2)))
  have hk : max (max D G) (max H (max (20*A*B^2) (F*2))) ≤ K := le_rfl
  simp only [max_le_iff] at hk
  have hCK := hD.trans hk.1.1
  have hS : Stable Set.univ κ := fun _ _ _ _ => Set.mem_univ _
  have hI : IntegerClosed Set.univ := fun _ _ _ => Set.mem_univ _
  refine ⟨K,hC.trans hCK,fun n hn r hr => ?_⟩
  apply ((hh n hn r hr).mono (mul_le_mul_of_nonneg_right hCK (exp_pos _).le)).imp
  intro ρ hv
  have hm' : Moving A D G Set.univ n r (slab n ρ) := hm hS hv
  refine ⟨hv.coherent,?_,?_,?_⟩
  · intro a d i o hp'
    obtain ⟨hi,ho,hl⟩ := hv.localized hp'
    have hR := power_mono hr (zero_le_one.trans hH) hk.2.1 (hG.trans hk.1.2)
    have hn' := zero_lt_one.trans_le hn
    exact ⟨hi.mono hn' hR,ho.mono hn' hR,
      fun u hu j hj hj' h₀ => (hl u hu j hj hj' h₀).mono hn' hR⟩
  · intro a d e f i o j k Δ hv' hx hΔ
    have hb := hm' hv' hx hΔ
    have hR := power_mono (hr.trans (bracket_ge n (spanScale e f) r))
      (zero_le_one.trans (hC.trans hD)) hk.1.1 hk.1.2
    exact ⟨hb.1.trans (mul_le_mul_of_nonneg_right hR (spatialWidth_pos (spanScale_pos _ _)).le),
      hb.2.trans (mul_le_mul_of_nonneg_right hR (beta_pos _).le)⟩
  · intro t a d a' d' i o i' o' ht hp'
    have hb := (hu hv hm' t ht).both ht hI hp'
    have hr' := hr.trans (bracket_ge n t r)
    rw [mul_pow,← Real.rpow_mul_natCast (zero_le_one.trans hr'),Nat.cast_ofNat,← mul_assoc] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right
      (power_mono hr' (by positivity) hk.2.2.1 hk.2.2.2) (beta_pos _).le)

end
end KPZ.RealMotion
