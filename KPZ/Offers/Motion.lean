module

public import KPZ.Offers.Count
public import KPZ.Encounter.Move

@[expose] public section

namespace KPZ.Offers

open MeasureTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Intervals Response Response.Ramp Response.Exposure
noncomputable section

variable {t S N a : ℝ≥0} {x y z : ℤ} {n m R L : ℕ} {A C D K M p q u v : ℝ} {B : Box}

open Coordinates Coordinates.Annulus Band
open Comparison.Endpoint Comparison.Shape Comparison.Motion

variable {T : Set ℝ} {J : Prizes} {s : ℝ≥0} {H r b c l : ℝ} {i j k : ℤ} {ω : Input}
    {w f g : List Move}

structure Control (T : Set ℝ) (J : Prizes) (s N : ℝ≥0) (H : ℝ) (ω : Input) : Prop
    extends Sampled T ω where
  zero : 0 ∈ T
  finish : (N:ℝ) ∈ T
  large : 1 ≤ s
  positive : 0 ≤ H
  estimate : ∀ {b c L : ℝ} {i j k : ℤ} {w : List Move}, b ∈ T → c ∈ T →
    0 ≤ b → (s:ℝ) ≤ c-b → c ≤ N → L ≤ beta s → (objective J N).Near ω L i w →
    Stop ω b (J.site i) w j → Stop ω c (J.site i) w k →
    |(k:ℝ)-j| ≤ H*spatialWidth (duration b c) ∧
    |Q0 (duration b c) j k (read ω b c)| ≤ H*beta (duration b c)

theorem from_moving (h : Sampled T ω) (h₀ : 0 ∈ T) (hN : (N:ℝ) ∈ T)
    (hs : 1 ≤ s) (hC : 1 ≤ C) (hp : 1 ≤ p) (hr : 1 ≤ r)
    (hH : C*bracket N s r^p ≤ H)
    (hm : ∀ i ∈ J.indices, Moving 1 C p T N r (around (J.site i) ω)) :
    Control T J s N H ω := by
  have hC₀ := zero_le_one.trans hC
  have hH₀ := (mul_nonneg hC₀
    (rpow_nonneg (zero_le_one.trans (hr.trans (bracket_ge _ _ _))) p)).trans hH
  refine ⟨h,h₀,hN,hs,hH₀,?_⟩
  intro b c L i j k w hb hc h₁ h₂ h₃ hL hw hj hk
  have hs₀ := zero_lt_one.trans_le hs
  have hbc : b < c := by linarith only [h₂,NNReal.coe_pos.mpr hs₀]
  have h₄ : s ≤ duration b c := by rw [← NNReal.coe_le_coe,span hbc.le]; exact h₂
  have h₅ : duration b c ≤ N := by rw [← NNReal.coe_le_coe,span hbc.le]; linarith
  have h₆ := h.free_problem h₀ hN (hs₀.trans_le (h₄.trans h₅)) hw
    (hL.trans (beta_mono hs₀ (h₄.trans h₅)))
  have h₇ := h.free_portion h₀ hN hb hc h₁ hbc h₃ hw hj hk
  have he : spanScale b c = duration b c := max_eq_right (hs.trans h₄)
  have h₈ := hm i hw.1.1 h₆ h₇ (Allowance.of_le (hs.trans (h₄.trans h₅)) hr h₆ h₇
    (by rw [he]; exact hL.trans (beta_mono hs₀ h₄)))
  simp only [he,Int.cast_sub,sub_sub_sub_cancel_right,passage_around] at h₈
  have hh := (mul_le_mul_of_nonneg_left (rpow_le_rpow
    (zero_le_one.trans (hr.trans (bracket_ge _ _ _))) (bracket_mono hs₀ h₄ N r)
    (zero_le_one.trans hp)) hC₀).trans hH
  exact ⟨h₈.1.trans (mul_le_mul_of_nonneg_right hh (spatialWidth_pos (span_pos hbc)).le),
    h₈.2.trans (mul_le_mul_of_nonneg_right hh (beta_pos _).le)⟩

theorem control : ∃ C p : ℝ, 1 ≤ C ∧ 1 ≤ p ∧
    ∀ {T : Set ℝ} {N s : ℝ≥0} {r H : ℝ}, T.Countable → 0 ∈ T → (N:ℝ) ∈ T →
    1 ≤ s → s ≤ N → 1 ≤ r → C*bracket N s r^p ≤ H → ∀ J : Prizes,
      Except Coordinates.law (J.indices.card*(C*exp (-r))) (Control (Band.cuts T) J s N H) := by
  obtain ⟨C,p,hC,hp,h⟩ := motion Range.estimates (le_refl (1:ℝ))
  refine ⟨C,p,hC,hp,?_⟩
  intro T N s r H hT h₀ hN hs hv hr hH J
  let E (i : ℤ) := {ω | ¬ Moving 1 C p (Band.cuts T) N r (around (J.site i) ω)}
  have he (i : ℤ) : Coordinates.law.real (E i) ≤ C*exp (-r) :=
    (h _ (cuts_countable hT) _ (hs.trans hv) _ hr).pull (around_law _)
  apply le_trans _ ((measureReal_biUnion_finset_le J.indices E).trans
    ((Finset.sum_le_sum fun i _ => he i).trans_eq (by rw [Finset.sum_const,nsmul_eq_mul])))
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [sampled hT] with ω hω hn
  by_contra hh
  exact hn (from_moving hω (subset_cuts _ h₀) (subset_cuts _ hN) hs hC hp hr hH
    fun i hi => Classical.byContradiction (p := Moving 1 C p (Band.cuts T) N r
      (around (J.site i) ω)) fun hm => hh (Set.mem_biUnion hi hm))

theorem Control.trace (h : Control T J s N H ω)
    (hb : b ∈ T) (hc : c ∈ T) (h₁ : 0 ≤ b) (h₂ : (s:ℝ) ≤ c-b)
    (h₃ : c ≤ N) (hl : l ≤ beta s)
    (hw : (objective J N).Near ω l i (f++w++g))
    (he : Coarse.Trace (objective J N) ω b c i f w g) :
    |earned b c w| ≤ (H+1)*beta (duration b c) := by
  have hs := zero_lt_one.trans_le h.large
  have hbc : b ≤ c := by linarith [NNReal.coe_pos.mpr hs]
  have ht : s ≤ duration b c := by rw [← NNReal.coe_le_coe,span hbc]; exact h₂
  have h₄ := h.trace_cost h.zero hb hc h.finish h₁ hbc h₃
    (h.valid h.zero h.finish N.coe_nonneg J) hw he rfl rfl
  have h₅ := (h.estimate hb hc h₁ h₂ h₃ hl hw
    ⟨f,w++g,List.append_assoc ..,he.front,rfl⟩
    ⟨f++w,g,rfl,h.concat h.zero hb hc h₁ hbc he.front he.middle,endpoint_append ..⟩).2
  have h₆ := (h.cost hb hc hbc he.middle rfl).2
  simp only [objective] at h₄ h₆
  rw [abs_le] at h₅ ⊢
  constructor <;> linarith only [h₄,h₅,h₆,beta_pos (duration b c),hl,beta_mono hs ht]

theorem Control.between (h : Control T J s N H ω) {e : ℝ} {r : ℤ}
    (hb : b ∈ T) (he : e ∈ T) (hc : c ∈ T) (h₁ : 0 ≤ b)
    (h₂ : 2*(s:ℝ) ≤ c-b) (h₃ : c ≤ N) (hbe : b ≤ e) (hec : e ≤ c)
    (hl : l ≤ beta s) (hw : (objective J N).Near ω l i w)
    (hj : Stop ω b (J.site i) w j) (hr : Stop ω e (J.site i) w r)
    (hk : Stop ω c (J.site i) w k) :
    |(r:ℝ)-j| ≤ 2*H*spatialWidth (duration b c) := by
  have hp := zero_lt_one.trans_le h.large
  have hs := NNReal.coe_pos.mpr hp
  have hbc := hbe.trans hec
  rcases le_total (s:ℝ) (e-b) with h'|h'
  · have ht : duration b e ≤ duration b c := by
      rw [← NNReal.coe_le_coe,span hbe,span hbc]
      linarith
    exact (h.estimate hb he h₁ h' (hec.trans h₃) hl hw hj hr).1.trans
      (mul_le_mul (by linarith only [h.positive])
        (spatialWidth_mono (span_pos (by linarith)) ht)
        (spatialWidth_pos (span_pos (by linarith))).le (by linarith only [h.positive]))
  have ha := (h.estimate hb hc h₁ (by linarith) h₃ hl hw hj hk).1
  have ht : duration e c ≤ duration b c := by
    rw [← NNReal.coe_le_coe,span hec,span hbc]
    linarith
  have hd := (h.estimate he hc (h₁.trans hbe) (by linarith) h₃ hl hw hr hk).1.trans
    (mul_le_mul_of_nonneg_left (spatialWidth_mono (span_pos (by linarith)) ht) h.positive)
  rw [abs_le] at ha hd ⊢
  constructor <;> linarith only [ha,hd]

theorem Control.range (h : Control T J s N H ω)
    (hb : b ∈ T) (hc : c ∈ T) (h₁ : 0 ≤ b) (h₂ : 2*(s:ℝ) ≤ c-b)
    (h₃ : c ≤ N) (hl : l ≤ beta s)
    (hw : (objective J N).Near ω l i (f++w++g))
    (he : Coarse.Trace (objective J N) ω b c i f w g)
    (hx : visits (endpoint (J.site i) f) w x) :
    |(x:ℝ)-endpoint (J.site i) f| ≤ 2*H*spatialWidth (duration b c) := by
  obtain ⟨u,v,rfl,rfl⟩ := hx
  have hbc : b ≤ c := by linarith [s.coe_nonneg]
  obtain ⟨e,he',hbe,hec,hu,_⟩ := h.cut hb hc hbc he.middle
  exact h.between hb he' hc h₁ h₂ h₃ hbe hec hl hw
    ⟨f,_,List.append_assoc ..,he.front,rfl⟩
    ⟨f++u,v++g,by simp,h.concat h.zero hb he' h₁ hbe he.front hu,endpoint_append ..⟩
    ⟨f++(u++v),g,rfl,h.concat h.zero hb hc h₁ hbc he.front he.middle,endpoint_append ..⟩

end
end KPZ.Offers
