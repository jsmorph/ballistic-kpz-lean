module

public import KPZ.Fields.BridgePanel

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration

variable {κ ε C D p : ℝ}

theorem two_bridged_panels (ha : AngularContraction) (hc : CenteredTail) (hκ : 0 < κ) :
    ∃ C D p δ ρ : ℝ, 0 < C ∧ 0 < D ∧ 0 < p ∧ 0 < δ ∧ 0 < ρ ∧ ρ ≤ 1/4 ∧
      ∀ᶠ L : ℝ≥0 in atTop, ∀ s : ℝ≥0, 0 < s → 4*s ≤ L+s →
        ∀ A : ℝ, 0 ≤ A → Bridges s A → ∀ x : ℤ, 0 ≤ x → (x : ℝ) ≤ ρ*↑(L+s) →
          ∀ u : ℝ, 1 ≤ u → u ≤ (L : ℝ)^δ → ∀ ε : ℝ, 0 < ε → ε ≤ 1/16 →
          (clocks (L+L)).real {ω | Q0 (L+L) 0 (2*x) ω <
            (1-2*ε)*(2*B (L+s) x) -
              (2+2*(D * beta (L+s) * ((↑(L+s) : ℝ)/s)^κ * u^p / ε^3 + A))} ≤
            2*C * exp (-u) := by
  obtain ⟨c,C,D,p,δ,hc,hc',hC,hD,hp,hδ,h⟩ := bridge_panel ha hc hκ
  obtain ⟨ρ,hρ,hρ',hs⟩ := mean_small (half_pos hc)
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hs.and mean_pair)
  refine ⟨C,D,p,δ,ρ,hC,hD,hp,hδ,hρ,hρ',?_⟩
  filter_upwards [h,eventually_ge_atTop T]
    with L h hL s hs hst A hA hb x hx hx' u hu hu' ε hε hε'
  let t := L+s
  let E := D * beta t * ((t : ℝ)/s)^κ * u^p / ε^3 + A
  have ht : T ≤ L+s := hL.trans (by simp)
  obtain ⟨hs₀,hm⟩ := hT _ ht
  have hb₀ := beta_pos t
  have hu₀ := zero_lt_one.trans_le hu
  have hE : 0 ≤ E := by unfold E; positivity
  have hB : B (L+s) x ≤ c*L := by
    apply (hs₀ x (by rwa [abs_of_nonneg (by exact_mod_cast hx)])).trans
    have hh : 4*(s : ℝ) ≤ ↑(L+s) := by exact_mod_cast hst
    rw [NNReal.coe_add] at hh ⊢
    nlinarith [s.coe_nonneg]
  have h₁ := ((measurePreserving_fst (μ := clocks L) (ν := clocks L)).measureReal_preimage
    (bridge_panel_measurable L t 0 c ε E).compl.nullMeasurableSet).le.trans
      (h s hs hst A hb u hu hu' ε hε (by linarith) 0)
  have h₂ := ((measurePreserving_snd (μ := clocks L) (ν := clocks L)).measureReal_preimage
    (bridge_panel_measurable L t (2*x) c ε E).compl.nullMeasurableSet).le.trans
      (h s hs hst A hb u hu hu' ε hε (by linarith) (2*x))
  rw [← (join_clocks L L).measureReal_preimage
    (measurableSet_lt (measurable_Q0 _ _ _) measurable_const).nullMeasurableSet,
    mul_assoc (2 : ℝ) C,two_mul (C * exp (-u))]
  apply le_trans _ ((measureReal_union_le _ _).trans (add_le_add h₁ h₂))
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (clocks_consistent L),
    Measure.quasiMeasurePreserving_snd.ae (clocks_consistent L),
    Measure.quasiMeasurePreserving_fst.ae (finite_depth L),
    Measure.quasiMeasurePreserving_snd.ae (finite_depth L),
    (join_clocks L L).quasiMeasurePreserving.ae (finite_depth (L+L))]
      with w hω hη hd hd' hj
  intro hn
  by_contra hh
  have h₃ : BridgePanel L t 0 c ε E w.1 := by_contra fun e => hh (.inl e)
  have h₄ : BridgePanel L t (2*x) c ε E w.2 := by_contra fun e => hh (.inr e)
  exact (bridge_pair hc hc' hε hε' hE hx hB hm h₃ h₄ hω hη hd hd' (hj 0)).not_gt hn

private theorem chance {ε C : ℝ} (hε : 0 < ε) :
    2*C * exp (-((4*C+1)/ε)) ≤ ε/2 := by
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  have hh := mul_le_mul_of_nonneg_left (add_one_le_exp ((4*C+1)/ε)) (half_pos hε).le
  apply le_trans _ hh
  field_simp
  linarith

private theorem cost (hε : 0 < ε) (hC : 0 < C) (b g : ℝ) :
    D*b*g*((4*C+1)/ε)^p/(ε/4)^3 = 64*D*(4*C+1)^p*b*g/ε^(p+3) := by
  rw [div_rpow (by positivity) hε.le,rpow_add hε,rpow_ofNat]
  field_simp
  ring

private theorem in_range {L t : ℝ≥0} {G A : ℝ} (hL : 0 < L) (ht : L ≤ t)
    (hA : 0 ≤ A) (hG : 1 ≤ G) (hC : 0 < C) (hD : 0 < D)
    (hp : 0 < p) (x : ℤ) (hε : 0 < ε) (hε' : ε ≤ 1/16)
    (h : (clocks (L+L)).real {ω | Q0 (L+L) 0 (2*x) ω <
      (1-2*(ε/4))*(2*B t x) - (2+2*(D*beta t*G*((4*C+1)/ε)^p/(ε/4)^3+A))}
      ≤ 2*C*exp (-((4*C+1)/ε))) :
    (1-ε)*B t x ≤ B (L+L) (2*x)/2 + A +
      (1 + 64*D*(4*C+1)^p + exp 1) * beta t * G / ε^(p+3) := by
  have hb := beta_pos t
  have hn := B_nonneg t x
  have h₁ := mean_from_lower (add_pos hL hL)
    (show 0 ≤ (1-2*(ε/4))*(2*B t x) from mul_nonneg (by linarith) (by positivity))
    (by positivity) (h.trans (chance hε))
  rw [cost hε hC] at h₁
  have hd : beta (L+L) ≤ 2*beta t := by
    rw [← two_mul]
    exact (beta_doubling hL).trans (mul_le_mul_of_nonneg_left (beta_mono hL ht) zero_le_two)
  have h₂ := mul_le_mul_of_nonneg_right hd (exp_pos 1).le
  have hh : beta t ≤ beta t * G / ε^(p+3) := (le_mul_of_one_le_right hb.le hG).trans
    (le_div_self (by positivity) (by positivity) (rpow_le_one hε.le (by linarith) (by positivity)))
  have h₃ := mul_le_mul_of_nonneg_right hh (exp_pos 1).le
  have h₄ := mul_nonneg (sq_nonneg ε) hn
  rw [add_mul,add_mul,add_mul,add_mul,one_mul,add_div,add_div,
    mul_assoc (exp 1),mul_div_assoc (exp 1)]
  linarith only [h₁,h₂,h₃,h₄,hh,beta_one_le t]

private theorem larger_cost {b B p P ε G : ℝ} (hb : 0 < b) (hb' : b ≤ B) (hp : p ≤ P)
    (hε : 0 < ε) (hε' : ε ≤ 1) (t : ℝ≥0) (hG : 1 ≤ G) :
    b*beta t*G/ε^p ≤ B*beta t*G/ε^P := by
  have hh := beta_pos t
  have hg := zero_le_one.trans hG
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb' hh.le) hg
  apply (div_le_div_of_nonneg_right h₁ (by positivity : 0 ≤ ε^p)).trans
  exact div_le_div_of_nonneg_left ((show 0 ≤ b*beta t*G by positivity).trans h₁)
    (by positivity) (rpow_le_rpow_of_exponent_ge hε hε' hp)

/-- A bridge of fixed duration s at each split gives a mean comparison along
the sequence t ↦ 2(t−s), with both spatial endpoints doubled. -/
def BridgeStep (κ : ℝ) : Prop :=
  ∃ C P ρ : ℝ, 0 < C ∧ 0 < P ∧ 0 < ρ ∧ ρ ≤ 1/4 ∧
    ∀ᶠ L : ℝ≥0 in atTop, ∀ s : ℝ≥0, 0 < s → 4*s ≤ L+s →
      ∀ A : ℝ, 0 ≤ A → Bridges s A → ∀ x : ℤ, 0 ≤ x → (x : ℝ) ≤ ρ*↑(L+s) →
        ∀ ε : ℝ, 0 < ε → ε ≤ 1/16 →
          (1-ε)*B (L+s) x ≤ B (L+L) (2*x)/2 + A +
            C * beta (L+s) * ((↑(L+s) : ℝ)/s)^κ / ε^P

theorem bridge_step (ha : AngularContraction) (hc : CenteredTail) (hκ : 0 < κ) :
    BridgeStep κ := by
  obtain ⟨C,D,p,δ,ρ,hC,hD,hp,hδ,hρ,hρ',h⟩ := two_bridged_panels ha hc hκ
  let b := 1 + 64*D*(4*C+1)^p + exp 1
  let d := (2*speed)*(4*C+1)^(1/δ)
  have hv := speed_pos
  have hb : 0 < b := by unfold b; positivity
  have hd : 0 < d := by unfold d; positivity
  refine ⟨max b d,max (p+3) (1/δ),ρ,lt_max_of_lt_left hb,by positivity,hρ,hρ',?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with L h hL s hs hst A hA hB x hx hx' ε hε hε'
  let u := (4*C+1)/ε
  have hu : 1 ≤ u := (one_le_div hε).mpr (by linarith)
  have hG := one_le_rpow ((one_le_div (NNReal.coe_pos.mpr hs)).mpr
    (NNReal.coe_le_coe.mpr (show s ≤ L+s by simp))) hκ.le
  rcases le_or_gt u ((L : ℝ)^δ) with hu'|hu'
  · have he := h s hs hst A hA hB x hx hx' u hu hu' (ε/4) (by positivity) (by linarith)
    exact (in_range hL (by simp) hA hG hC hD hp x hε hε' he).trans (add_le_add le_rfl
      (larger_cost hb (le_max_left _ _) (le_max_left _ _) hε (by linarith) _ hG))
  · have hL' : (L : ℝ) ≤ u^(1/δ) := by
      have hh := rpow_le_rpow (by positivity) hu'.le (by positivity : 0 ≤ 1/δ)
      rwa [← rpow_mul L.coe_nonneg,mul_one_div_cancel hδ.ne',rpow_one] at hh
    have hh := mul_le_mul_of_nonneg_left hL' (show 0 ≤ 2*speed by positivity)
    unfold u at hh
    rw [div_rpow (by positivity) hε.le,← mul_div_assoc] at hh
    apply le_add_of_nonneg_of_le (add_nonneg (div_nonneg (B_nonneg _ _) zero_le_two) hA)
    apply (mul_le_of_le_one_left (B_nonneg (L+s) x) (by linarith : 1-ε ≤ 1)).trans
    apply (B_upper _ _).trans
    have hle : (↑(L+s) : ℝ) ≤ 2*L := by
      have e : 4*(s : ℝ) ≤ ↑(L+s) := by exact_mod_cast hst
      rw [NNReal.coe_add] at e ⊢
      linarith [s.coe_nonneg]
    apply (mul_le_mul_of_nonneg_left hle hv.le).trans
    rw [← mul_assoc,mul_comm speed]
    apply hh.trans
    apply le_trans _ (larger_cost hd (le_max_right _ _) (le_max_right _ _) hε (by linarith) _ hG)
    exact div_le_div_of_nonneg_right
      ((le_mul_of_one_le_right hd.le (beta_one_le _)).trans
        (le_mul_of_one_le_right (mul_nonneg hd.le (beta_pos _).le) hG)) (by positivity)

end
end KPZ.Fields
