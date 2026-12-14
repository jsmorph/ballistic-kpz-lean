module

public import KPZ.Fields.PanelFar

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Intervals

variable {t : ℝ≥0} {x y z : ℤ} {c ε E : ℝ} {ω η : Slice}

def Panel (t : ℝ≥0) (x : ℤ) (c ε E : ℝ) (ω : Slice) : Prop :=
  Restricted t ω ∧ FarLower t c ω ∧ PanelLower t ε E (relabel (Equiv.addRight x) ω)

theorem panel_measurable (t : ℝ≥0) (x : ℤ) (c ε E : ℝ) :
    MeasurableSet {ω | Panel t x c ε E ω} :=
  (restricted_measurable t).inter ((far_lower_measurable t c).inter
    ((panel_lower_measurable _ _ _).preimage (relabel_clocks _ t).measurable))

theorem Panel.mono (h : Panel t x c ε E ω) {D : ℝ} (he : E ≤ D) : Panel t x c ε D ω := by
  refine ⟨h.1,h.2.1,?_⟩
  intro z hz
  have hh {q : ℝ} (g : RoundedLower t z ε E q) : RoundedLower t z ε D q := by
    obtain ⟨a,h₁,h₂,h₃⟩ := g
    exact ⟨a,h₁,h₂,h₃.trans (add_le_add le_rfl he)⟩
  exact ⟨hh (h.2.2 _ hz).1,hh (h.2.2 _ hz).2⟩

theorem panel_bound (hw : WindowTail) (hc : CenteredTail) :
    ∃ c C p δ : ℝ, 0 < c ∧ 0 < C ∧ 0 < p ∧ 0 < δ ∧ ∀ᶠ t : ℝ≥0 in atTop,
      ∀ u : ℝ, 1 ≤ u → u ≤ (t : ℝ)^δ → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ x : ℤ,
        (clocks t).real {ω | ¬Panel t x c ε (C*beta t*u^p/ε^3) ω} ≤ C*exp (-u) := by
  obtain ⟨C,p,d,hC,hp,hd,h⟩ := panel_lower hw hc
  obtain ⟨c,hc,_,hf⟩ := far_lower hw
  let D := 1 + (6*(2*maxSpeed+1)+1 + C)
  have hm := maxSpeed_pos
  have hD : C ≤ D := by unfold D; linarith
  refine ⟨c,D,p,min d (1/8),hc,hC.trans_le hD,hp,by positivity,?_⟩
  filter_upwards [h,hf,eventually_ge_atTop 1] with t h hf ht u hu hu' ε hε hε' x
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hu₁ := hu'.trans (rpow_le_rpow_of_exponent_le ht' (min_le_left _ _))
  have hu₂ := hu'.trans (rpow_le_rpow_of_exponent_le ht' (min_le_right _ _))
  have hu₃ : u ≤ t := hu₂.trans (by
    simpa using rpow_le_rpow_of_exponent_le ht' (by norm_num : (1/8 : ℝ) ≤ 1))
  have hr := (restricted_estimate t).trans (exp_monotone (neg_le_neg hu₃))
  have hl := ((relabel_clocks (Equiv.addRight x) t).measureReal_preimage
    (panel_lower_measurable t ε (C*beta t*u^p/ε^3)).compl.nullMeasurableSet).le.trans
      (h u hu hu₁ ε hε hε')
  apply le_trans _ ((measureReal_union_le _ _).trans
    ((add_le_add hr ((measureReal_union_le _ _).trans (add_le_add (hf u hu hu₂) hl))).trans ?_))
  · apply measureReal_mono _ (measure_ne_top _ _)
    intro ω hn
    by_contra he
    apply hn
    have h₁ : Panel t x c ε (C*beta t*u^p/ε^3) ω :=
      ⟨by_contra fun h' => he (.inl h'),by_contra fun h' => he (.inr (.inl h')),
        by_contra fun h' => he (.inr (.inr h'))⟩
    have hb := beta_pos t
    have hu₀ := zero_lt_one.trans_le hu
    exact h₁.mono (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD hb.le)
        (by positivity)) (by positivity))
  · unfold D
    exact le_of_eq (by ring)

private theorem rounded_pair (hε : 0 < ε) (hε' : ε ≤ 1/16) (hx : 0 ≤ x)
    (hm : ∀ x a b : ℤ, 2*|x| ≤ a+b → |(a : ℝ)| ≤ t/2 → |(b : ℝ)| ≤ t/2 →
      2*B t x ≤ B t a + B t b + 2)
    {L R : ℝ} (hl : RoundedLower t z ε E L) (hr : RoundedLower t (z-outward t x) ε E R) :
    (1-2*ε)*(2*B t x) - (2+2*E) ≤ L+R := by
  obtain ⟨a,ha,ha',ha''⟩ := hl
  obtain ⟨b,hb,hb',hb''⟩ := hr
  have hs : 2*|x| ≤ a + -b := by
    rw [abs_of_nonneg hx]
    rw [abs_le] at ha' hb'
    unfold outward at hb'
    omega
  have hh := hm x a (-b) hs ha (by simpa using hb)
  rw [B_even] at hh
  linarith only [ha'',hb'',mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ 1-2*ε),hε]

theorem panel_pair (hc : 0 < c) (hε : 0 < ε) (hε' : ε ≤ 1/16) (he : 0 ≤ E)
    (hx : 0 ≤ x) (hb : B t x ≤ c*t)
    (hm : ∀ x a b : ℤ, 2*|x| ≤ a+b → |(a : ℝ)| ≤ t/2 → |(b : ℝ)| ≤ t/2 →
      2*B t x ≤ B t a + B t b + 2)
    (h₁ : Panel t 0 c ε E ω) (h₂ : Panel t (outward t x) c ε E η)
    (hω : Consistent ω) (hη : Consistent η)
    (hd : ∀ i, FiniteDepth ω i) (hd' : ∀ i, FiniteDepth η i)
    (hj : FiniteDepth (join (ω,η)) 0) :
    (1-2*ε)*(2*B t x) - (2+2*E) ≤ Q0 (t+t) 0 (outward t x) (join (ω,η)) := by
  have h₀ := mul_nonneg hε.le (B_nonneg t x)
  cases h : passageScore 0 (outward t x) (join (ω,η)) using WithBot.recBotCoe with
  | bot =>
    simp only [Q0,score0,h,WithBot.unbotD_bot,Nat.cast_zero,sub_zero,NNReal.coe_add]
    linarith only [B_upper t x,h₀,he]
  | coe n =>
    obtain ⟨z,k,l,hk,hl,rfl⟩ := passage_split hd hd' hω hη hj h
    have hq : Q0 (t+t) 0 (outward t x) (join (ω,η)) =
        Q0 t 0 z ω + Q0 t z (outward t x) η := by
      unfold Q0
      rw [score0_eq h,score0_eq hk,score0_eq hl,NNReal.coe_add,
        show ((Add.add k l : ℕ) : ℝ) = (k : ℝ) + l from Nat.cast_add k l]
      ring
    rw [hq]
    have hz := h₁.1 z (by simp [hk])
    have hL := h₁.2.1 0 z (by rw [Int.cast_zero,abs_zero]; exact mul_nonneg maxSpeed_pos.le t.coe_nonneg)
    have hR := h₂.2.1 z (outward t x) hz
    have ht := mul_nonneg hc.le t.coe_nonneg
    rcases le_or_gt |(z : ℝ)| ((t : ℝ)/4) with hz'|hz'
    · rcases le_or_gt |((outward t x : ℤ) : ℝ)-z| ((t : ℝ)/4) with hv|hv
      · have h₃ := (h₁.2.2 z hz').1
        have h₄ := (h₂.2.2 (z-outward t x) (by rwa [Int.cast_sub,abs_sub_comm])).2
        simp only [Q0_shift,add_zero,zero_add,sub_add_cancel] at h₃ h₄
        exact rounded_pair hε hε' hx hm h₃ h₄
      · linarith only [hR.2 hv,hL.1,hb,h₀,ht,he]
    · linarith only [hL.2 (by simpa using hz'),hR.1,hb,h₀,ht,he]

end
end KPZ.Fields
