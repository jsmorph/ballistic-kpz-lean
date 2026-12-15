module

public import KPZ.Offers.Labels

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

theorem Control.global (h : Control T J s N H ω) (hN : 2*(s:ℝ) ≤ N)
    (hl : l ≤ beta s) (hw : (objective J N).Near ω l i w)
    (hb : b ∈ T) (h₁ : 0 ≤ b) (h₂ : b ≤ N) (hx : Stop ω b (J.site i) w x) :
    |(x:ℝ)-J.site i| ≤ 2*H*spatialWidth N := by
  have he : duration 0 N = N := by
    apply NNReal.eq
    rw [span N.coe_nonneg,sub_zero]
  rw [← he]
  exact h.between h.zero hb h.finish le_rfl (by rwa [sub_zero]) le_rfl h₁ h₂ hl hw
    ⟨[],w,rfl,h.empty _ h.zero,rfl⟩ hx
    (k := endpoint (J.site i) w) ⟨w,[],(List.append_nil w).symm,hw.1.2.1,rfl⟩

theorem Control.track (h : Control T J s N H ω) (hH : 1 ≤ H)
    (ha : (a:ℝ) ∈ T) (hb : ((a+S:ℝ≥0):ℝ) ∈ T)
    (hS : 2*(s:ℝ) ≤ S) (hN : a+S ≤ N) (hl : l ≤ beta s)
    (hc : 2*H*beta S ≤ D) (hw : (objective J N).Near ω l i w)
    (hx : Stop ω a (J.site i) w x) :
    Tracked J a S N l D (Diameter.span (2*H) S) x (timeline ω) ∧
    x/(Diameter.span (2*H) S:ℤ) ∈ labels J S N (Diameter.span (2*H) S) := by
  have hs := NNReal.coe_pos.mpr (zero_lt_one.trans_le h.large)
  have hS' : 0 < S := NNReal.coe_pos.mp (by linarith)
  have hSN := (le_add_of_nonneg_left a.coe_nonneg).trans hN
  have ht := NNReal.coe_le_coe.mpr hN
  have h₂ : 2*(s:ℝ) ≤ ((a+S:ℝ≥0):ℝ)-a := by rw [NNReal.coe_add,add_sub_cancel_left]; exact hS
  have h₃ : 2*(s:ℝ) ≤ N := hS.trans (NNReal.coe_le_coe.mpr hSN)
  refine ⟨?_,label_mem hS' hSN (by linarith : 0 < 2*H) hw.1.1
    (h.global h₃ hl hw ha a.coe_nonneg ((le_add_of_nonneg_right S.coe_nonneg).trans ht) hx)⟩
  have hab : (a:ℝ) ≤ ((a+S:ℝ≥0):ℝ) := by rw [NNReal.coe_add]; exact le_add_of_nonneg_right S.coe_nonneg
  have he : duration a (a+S:ℝ≥0) = S := by
    apply NNReal.eq
    rw [span hab,NNReal.coe_add,add_sub_cancel_left]
  obtain ⟨k,hk⟩ := h.stop h.zero hb h.finish (a.coe_nonneg.trans hab) ht hw.1.2.1
  obtain ⟨f,w,g,rfl,he',rfl,rfl⟩ := h.portion h.zero ha hb h.finish a.coe_nonneg hab ht hw.1 hx hk
  refine ⟨i,he'.start,f,w,g,he'.front,rfl,he'.middle,he'.back,?_,?_,?_⟩
  · have hh := hw.2
    simp only [objective,Coarse.Problem.total,earned,score_append,Nat.cast_add] at hh
    simp only [timeline]
    linarith only [hh]
  · apply inside.of_visits
    intro z hz
    have hh := h.range ha hb a.coe_nonneg h₂ ht hl hw he' hz
    rw [he] at hh
    exact Ramp.window_iff.mpr (hh.trans (Nat.le_ceil _))
  · have hh := h.trace ha hb a.coe_nonneg (by linarith) ht hl hw he'
    rw [he,earned,NNReal.coe_add,add_sub_cancel_left] at hh
    have hu := mul_le_mul_of_nonneg_right (by linarith : H+1 ≤ 2*H) (beta_pos S).le
    linarith only [abs_le.mp hh,hc,hu]

theorem Control.ready (h : Control T J s N H ω) (hH : 1 ≤ H)
    (ha : (a:ℝ) ∈ T) (hb : ((a+S:ℝ≥0):ℝ) ∈ T)
    (hS : 2*(s:ℝ) ≤ S) (hN : a+S ≤ N) (hA : A ≤ beta s) (hc : 2*H*beta S ≤ D) :
    Ready J a S N A D (Diameter.span (2*H) S) (labels J S N (Diameter.span (2*H) S)) (timeline ω) := by
  have ht := (le_add_of_nonneg_right S.coe_nonneg).trans hN
  constructor
  · obtain ⟨i,w,h₁,h₂⟩ := (h.valid h.zero h.finish N.coe_nonneg J).attained
    obtain ⟨x,hx⟩ := h.stop h.zero ha h.finish a.coe_nonneg (NNReal.coe_le_coe.mpr ht) h₁.2.1
    exact ⟨x,h.track hH ha hb hS hN (beta_pos _).le hc ⟨h₁,by rw [h₂,add_zero]⟩ hx⟩
  intro x hx
  obtain ⟨i,w,hw,hx⟩ := hx.near h.toSampled h.zero ha h.finish ht
  exact h.track hH ha hb hS hN hA hc hw hx

theorem ready_measurable (J : Prizes) (a S N : ℝ≥0) (A D : ℝ) (d : ℕ) (G : Box) :
    MeasurableSet {ξ | Ready J a S N A D d G ξ} := by
  simp only [Ready,Set.ofPred_and,Set.ofPred_exists,Set.ofPred_forall,imp_iff_or_not,Set.ofPred_or]
  exact (MeasurableSet.iUnion fun x =>
    (tracked_measurable _ _ _ _ _ _ _ x).inter (MeasurableSet.const _)).inter
    (MeasurableSet.iInter fun x =>
      ((tracked_measurable _ _ _ _ _ _ _ x).inter (MeasurableSet.const _)).union
        (Encounter.eligible_measurable _ _ _ _ _).compl)

end
end KPZ.Offers
