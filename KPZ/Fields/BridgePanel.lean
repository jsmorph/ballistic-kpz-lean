module

public import KPZ.Fields.BridgeLower
public import KPZ.Fields.PanelFar
public import KPZ.Fields.Iterate

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Intervals

variable {L s t : ℝ≥0} {x y z : ℤ} {c ε E κ : ℝ} {ω η : Slice}

theorem AngularContraction.loss_pos (ha : AngularContraction) {z : ℝ}
    (hz : 0 < z) (hz' : z ≤ 1) : 0 < loss z := by
  obtain ⟨r,_,hr,h⟩ := ha.geometric
  obtain ⟨t,h,ht⟩ := (h.and (eventually_gt_atTop 0)).exists
  have hw := angularWidth_pos ht
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (show 0 < z / (2*angularWidth t) by positivity) hr
  rw [lt_div_iff₀ (by positivity : 0 < 2*angularWidth t)] at hn
  by_contra! h'
  have hb := beta_div_pos (ht.trans_le (le_dyadic t n))
  have hl : z ≤ angularWidth (dyadic t n) := le_width ⟨hz.le,hz'⟩ (h'.trans hb.le)
  linarith only [hl,(h n).1,hn]

theorem AngularContraction.angular_tendsto (ha : AngularContraction) :
    Tendsto angularWidth atTop (𝓝[>] 0) :=
  (width_tendsto fun _ hx hu => ha.loss_pos hx hu).comp beta_div_tendsto_pos

def BridgePanel (L t : ℝ≥0) (x : ℤ) (c ε E : ℝ) (ω : Slice) : Prop :=
  Restricted L ω ∧ FarLower L c ω ∧ BridgeLower L t ε E (relabel (Equiv.addRight x) ω)

theorem bridge_panel_measurable (L t : ℝ≥0) (x : ℤ) (c ε E : ℝ) :
    MeasurableSet {ω | BridgePanel L t x c ε E ω} :=
  (restricted_measurable L).inter ((far_lower_measurable L c).inter
    ((bridge_lower_measurable _ _ _ _).preimage (relabel_clocks _ L).measurable))

theorem bridge_panel (ha : AngularContraction) (hc : CenteredTail) (hκ : 0 < κ) :
    ∃ c C D p δ : ℝ, 0 < c ∧ c ≤ speed ∧ 0 < C ∧ 0 < D ∧ 0 < p ∧ 0 < δ ∧
      ∀ᶠ L : ℝ≥0 in atTop, ∀ s : ℝ≥0, 0 < s → 4*s ≤ L+s →
        ∀ A : ℝ, Bridges s A → ∀ u : ℝ, 1 ≤ u → u ≤ (L : ℝ)^δ →
          ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ x : ℤ,
          (clocks L).real {ω | ¬BridgePanel L (L+s) x c ε
            (D * beta (L+s) * ((↑(L+s) : ℝ)/s)^κ * u^p / ε^3 + A) ω} ≤ C*exp (-u) := by
  obtain ⟨C,D,p,d,hC,hD,hp,hd,h⟩ := anchor_lower hc hκ
  obtain ⟨c,hc,hc',hf⟩ := far_lower_of_loss (ha.loss_pos (by norm_num) (by norm_num))
  let P := 1 + (6*(2*maxSpeed+1)+1 + 4*C)
  have hm := maxSpeed_pos
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  refine ⟨c,P,D,p,min d (1/8),hc,hc',by unfold P; positivity,hD,hp,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop T,hf,eventually_ge_atTop 1]
    with L hL hf hL' s hs hst A hb u hu hu' ε hε hε' x
  have hL₀ : (1 : ℝ) ≤ L := by exact_mod_cast hL'
  have hLt : L ≤ L+s := by simp
  have hu₁ := (hu'.trans (rpow_le_rpow_of_exponent_le hL₀ (min_le_left _ _))).trans
    (rpow_le_rpow L.coe_nonneg (NNReal.coe_le_coe.mpr hLt) hd.le)
  have hu₂ := hu'.trans (rpow_le_rpow_of_exponent_le hL₀ (min_le_right _ _))
  have hu₃ : u ≤ L := hu₂.trans (by
    simpa using rpow_le_rpow_of_exponent_le hL₀ (by norm_num : (1/8 : ℝ) ≤ 1))
  have hr := (restricted_estimate L).trans (exp_monotone (neg_le_neg hu₃))
  have he := hT _ (hL.trans hLt) s hs (by simp) u hu hu₁ ε hε hε'
  let E := D * beta (L+s) * ((↑(L+s) : ℝ)/s)^κ * u^p / ε^3
  have hl := ((relabel_clocks (Equiv.addRight x) L).measureReal_preimage
    (bridge_lower_measurable L (L+s) ε (E+A)).compl.nullMeasurableSet).le.trans
    ((bridge_lower hs hst hb ε E).trans (mul_le_mul_of_nonneg_left he (by norm_num)))
  apply le_trans _ ((measureReal_union_le _ _).trans
    ((add_le_add hr ((measureReal_union_le _ _).trans (add_le_add (hf u hu hu₂) hl))).trans ?_))
  · apply measureReal_mono _ (measure_ne_top _ _)
    intro ω hn
    by_contra he
    apply hn
    exact ⟨by_contra fun h' => he (.inl h'),by_contra fun h' => he (.inr (.inl h')),
      by_contra fun h' => he (.inr (.inr h'))⟩
  · unfold P
    exact le_of_eq (by ring)

theorem bridge_pair (hc : 0 < c) (hc' : c ≤ speed) (hε : 0 < ε) (hε' : ε ≤ 1/16) (he : 0 ≤ E)
    (hx : 0 ≤ x) (hb : B t x ≤ c*L)
    (hm : ∀ x a b : ℤ, 2*|x| ≤ a+b → |(a : ℝ)| ≤ t/2 → |(b : ℝ)| ≤ t/2 →
      2*B t x ≤ B t a + B t b + 2)
    (h₁ : BridgePanel L t 0 c ε E ω) (h₂ : BridgePanel L t (2*x) c ε E η)
    (hω : Consistent ω) (hη : Consistent η)
    (hd : ∀ i, FiniteDepth ω i) (hd' : ∀ i, FiniteDepth η i)
    (hj : FiniteDepth (join (ω,η)) 0) :
    (1-2*ε)*(2*B t x) - (2+2*E) ≤ Q0 (L+L) 0 (2*x) (join (ω,η)) := by
  have h₀ := mul_nonneg hε.le (B_nonneg t x)
  cases h : passageScore 0 (2*x) (join (ω,η)) using WithBot.recBotCoe with
  | bot =>
    simp only [Q0,score0,h,WithBot.unbotD_bot,Nat.cast_zero,sub_zero,NNReal.coe_add]
    linarith only [hb,h₀,he,mul_le_mul_of_nonneg_right hc' L.coe_nonneg]
  | coe n =>
    obtain ⟨z,k,l,hk,hl,rfl⟩ := passage_split hd hd' hω hη hj h
    have hq : Q0 (L+L) 0 (2*x) (join (ω,η)) =
        Q0 L 0 z ω + Q0 L z (2*x) η := by
      unfold Q0
      rw [score0_eq h,score0_eq hk,score0_eq hl,NNReal.coe_add,
        show ((Add.add k l : ℕ) : ℝ) = (k : ℝ) + l from Nat.cast_add k l]
      ring
    rw [hq]
    have hz := h₁.1 z (by simp [hk])
    have hL := h₁.2.1 0 z (by rw [Int.cast_zero,abs_zero]; exact mul_nonneg maxSpeed_pos.le L.coe_nonneg)
    have hR := h₂.2.1 z (2*x) hz
    have ht := mul_nonneg hc.le L.coe_nonneg
    rcases le_or_gt |(z : ℝ)| ((L : ℝ)/4) with hz'|hz'
    · rcases le_or_gt |((2*x : ℤ) : ℝ)-z| ((L : ℝ)/4) with hv|hv
      · have h₃ := (h₁.2.2 z hz').1
        have h₄ := (h₂.2.2 (2*x - z) (by rwa [Int.cast_sub])).2
        rw [neg_sub] at h₄
        simp only [score_shift,Q0_shift,add_zero,zero_add,sub_add_cancel] at h₃ h₄
        obtain ⟨a,ha,ha',ha''⟩ := h₃.resolve_left (by simp [hk])
        obtain ⟨b,hb,hb',hb''⟩ := h₄.resolve_left (by simp [hl])
        have hs : 2*|x| ≤ a+b := by rw [abs_of_nonneg hx]; omega
        have hh := hm x a b hs ha' hb'
        linarith only [ha'',hb'',mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ 1-2*ε),hε]
      · linarith only [hR.2 hv,hL.1,hb,h₀,ht,he]
    · linarith only [hL.2 (by simpa using hz'),hR.1,hb,h₀,ht,he]

end
end KPZ.Fields
