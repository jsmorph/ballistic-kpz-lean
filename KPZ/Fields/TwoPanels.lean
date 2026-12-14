module

public import KPZ.Fields.Panels

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration

theorem two_panels (hw : WindowTail) (hc : CenteredTail) :
    ∃ C p δ ρ : ℝ, 0 < C ∧ 0 < p ∧ 0 < δ ∧ 0 < ρ ∧ ρ ≤ 1/4 ∧
    ∀ᶠ t : ℝ≥0 in atTop, ∀ x : ℤ, 0 ≤ x → (x : ℝ) ≤ ρ*t →
      ∀ u : ℝ, 1 ≤ u → u ≤ (t : ℝ)^δ → ∀ ε : ℝ, 0 < ε → ε ≤ 1/16 →
        (clocks (t+t)).real {ω | Q0 (t+t) 0 (outward t x) ω <
          (1-2*ε)*(2*B t x) - (2+2*(C*beta t*u^p/ε^3))} ≤ 2*C*exp (-u) := by
  obtain ⟨c,C,p,δ,hc,hC,hp,hδ,h⟩ := panel_bound hw hc
  obtain ⟨ρ,hρ,hρ',hs⟩ := mean_small hc
  refine ⟨C,p,δ,ρ,hC,hp,hδ,hρ,hρ',?_⟩
  filter_upwards [h,hs,mean_pair] with t h hs hm x hx hx' u hu hu' ε hε hε'
  let E := C*beta t*u^p/ε^3
  have hb := beta_pos t
  have hu₀ := zero_lt_one.trans_le hu
  have hE : 0 ≤ E := by unfold E; positivity
  have hB := hs x (by rwa [abs_of_nonneg (by exact_mod_cast hx)])
  have h₁ := ((measurePreserving_fst (μ := clocks t) (ν := clocks t)).measureReal_preimage
    (panel_measurable t 0 c ε E).compl.nullMeasurableSet).le.trans
      (h u hu hu' ε hε (by linarith) 0)
  have h₂ := ((measurePreserving_snd (μ := clocks t) (ν := clocks t)).measureReal_preimage
    (panel_measurable t (outward t x) c ε E).compl.nullMeasurableSet).le.trans
      (h u hu hu' ε hε (by linarith) (outward t x))
  rw [← (join_clocks t t).measureReal_preimage
    (measurableSet_lt (measurable_Q0 _ _ _) measurable_const).nullMeasurableSet,
    mul_assoc (2 : ℝ) C,two_mul (C * exp (-u))]
  apply le_trans _ ((measureReal_union_le _ _).trans (add_le_add h₁ h₂))
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (clocks_consistent t),
    Measure.quasiMeasurePreserving_snd.ae (clocks_consistent t),
    Measure.quasiMeasurePreserving_fst.ae (finite_depth t),
    Measure.quasiMeasurePreserving_snd.ae (finite_depth t),
    (join_clocks t t).quasiMeasurePreserving.ae (finite_depth (t+t))]
      with w hω hη hd hd' hj
  intro hn
  by_contra hh
  have h₃ : Panel t 0 c ε E w.1 := by_contra fun e => hh (.inl e)
  have h₄ : Panel t (outward t x) c ε E w.2 := by_contra fun e => hh (.inr e)
  exact (panel_pair hc hε hε' hE hx hB hm h₃ h₄ hω hη hd hd' (hj 0)).not_gt hn

private theorem chance_reduce {ε C : ℝ} (hε : 0 < ε) :
    2*C * exp (-((4*C+1)/ε)) ≤ ε/2 := by
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  have hh := mul_le_mul_of_nonneg_left (add_one_le_exp ((4*C+1)/ε)) (half_pos hε).le
  apply le_trans _ hh
  field_simp
  linarith

private theorem cost_reduce {ε C p : ℝ} (hε : 0 < ε) (hC : 0 < C) (b : ℝ) :
    C*b*((4*C+1)/ε)^p/(ε/4)^3 = 64*C*(4*C+1)^p*b/ε^(p+3) := by
  rw [div_rpow (by positivity) hε.le,rpow_add hε,rpow_ofNat]
  field_simp
  ring

private theorem panel_in_range {ε C p : ℝ} {t : ℝ≥0} (ht : 0 < t) (hC : 0 < C)
    (hp : 0 < p) (x : ℤ) (hε : 0 < ε) (hε' : ε ≤ 1/16)
    (h : (clocks (t+t)).real {ω | Q0 (t+t) 0 (outward t x) ω <
      (1-2*(ε/4))*(2*B t x) - (2+2*(C*beta t*((4*C+1)/ε)^p/(ε/4)^3))}
      ≤ 2*C*exp (-((4*C+1)/ε))) :
    (1-ε)*B t x ≤ B (t+t) (outward t x)/2 +
      (1 + 64*C*(4*C+1)^p + exp 1) * beta t / ε^(p+3) := by
  have hb := beta_pos t
  have hn := B_nonneg t x
  have h₁ := mean_from_lower (add_pos ht ht)
    (show 0 ≤ (1-2*(ε/4))*(2*B t x) from mul_nonneg (by linarith) (by positivity))
    (by positivity) (h.trans (chance_reduce hε))
  rw [cost_reduce hε hC] at h₁
  have hd : beta (t+t) ≤ 2*beta t := by rw [← two_mul]; exact beta_doubling ht
  have h₂ := mul_le_mul_of_nonneg_right hd (exp_pos 1).le
  have hh : beta t ≤ beta t / ε^(p+3) :=
    le_div_self hb.le (by positivity) (rpow_le_one hε.le (by linarith) (by positivity))
  have h₃ := mul_le_mul_of_nonneg_right hh (exp_pos 1).le
  have h₄ := mul_nonneg (sq_nonneg ε) hn
  rw [add_mul,add_mul,one_mul,add_div,add_div,mul_div_assoc (exp 1)]
  linarith only [h₁,h₂,h₃,h₄,hh,beta_one_le t]

private theorem larger_penalty {b B p P ε : ℝ} (hb : 0 < b) (hb' : b ≤ B) (hp : p ≤ P)
    (hε : 0 < ε) (hε' : ε ≤ 1) (t : ℝ≥0) :
    b*beta t/ε^p ≤ B*beta t/ε^P := by
  have hh := beta_pos t
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb' hh.le)
    (by positivity : 0 ≤ ε^p)).trans
  exact div_le_div_of_nonneg_left (mul_nonneg (hb.le.trans hb') hh.le) (by positivity)
    (rpow_le_rpow_of_exponent_ge hε hε' hp)

theorem CenteredTail.mean_step (hc : CenteredTail) (hw : WindowTail) : MeanStep := by
  obtain ⟨C,p,δ,ρ,hC,hp,hδ,hρ,hρ',h⟩ := two_panels hw hc
  let b := 1 + 64*C*(4*C+1)^p + exp 1
  let d := speed*(4*C+1)^(1/δ)
  have hv := speed_pos
  have hb : 0 < b := by unfold b; positivity
  have hd : 0 < d := by unfold d; positivity
  refine ⟨max b d,max (p+3) (1/δ),ρ,lt_max_of_lt_left hb,by positivity,hρ,hρ',?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with t h ht x hx hx' ε hε hε'
  let u := (4*C+1)/ε
  have hu : 1 ≤ u := (one_le_div hε).mpr (by linarith)
  rcases le_or_gt u ((t : ℝ)^δ) with hu'|hu'
  · have he := h x hx hx' u hu hu' (ε/4) (by positivity) (by linarith)
    exact (panel_in_range ht hC hp x hε hε' he).trans (add_le_add le_rfl
      (larger_penalty hb (le_max_left _ _) (le_max_left _ _) hε (by linarith) _))
  · have ht' : (t : ℝ) ≤ u^(1/δ) := by
      have hh := rpow_le_rpow (by positivity) hu'.le (by positivity : 0 ≤ 1/δ)
      rwa [← rpow_mul t.coe_nonneg,mul_one_div_cancel hδ.ne',rpow_one] at hh
    have hh := mul_le_mul_of_nonneg_left ht' hv.le
    unfold u at hh
    rw [div_rpow (by positivity) hε.le,← mul_div_assoc] at hh
    apply le_add_of_nonneg_of_le (div_nonneg (B_nonneg _ _) zero_le_two)
    apply (mul_le_of_le_one_left (B_nonneg t x) (by linarith : 1-ε ≤ 1)).trans
    apply (B_upper _ _).trans
    apply hh.trans
    apply le_trans _ (larger_penalty hd (le_max_right _ _) (le_max_right _ _) hε (by linarith) t)
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hd.le (beta_one_le _)) (by positivity)

theorem local_of_centered (hg : BetaGrowth) (ha : AngularContraction)
    (hm : NearMean) (hc : CenteredTail) {q : ℝ} (hq : q < 1) : LocalKernel q := by
  have hw := ((hc.near ha hm).fan hg).window hg
  exact local_kernel hw (hc.point hg ha hw (hc.mean_step hw)) hq

end
end KPZ.Fields
