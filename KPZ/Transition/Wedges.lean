module

public import KPZ.Transition.Conditional
public import KPZ.Flat.PeakLimit
import KPZ.Profiles.Cdf
public import KPZDirectedLandscape.Frozen.Defs.IsDLLaw

@[expose] public section

namespace KPZ.Transition

open MeasureTheory ProbabilityTheory Filter Topology
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Set
noncomputable section

variable {σ : LineLaw} {P Q : FieldLaw} {τ : Time}

open Real Flat.Tents
open Flat (NearZero scale)

theorem linear_loss {F : Passage} {η : ℝ} (h : Free.Coercive η (Laws.reverseField F))
    (hη : 0 < η) (τ : Time) (y : ℝ) :
    ∃ c A : ℝ, 0 < c ∧ ∀ x, offer τ (0,F) y x + c*|x| ≤ A := by
  obtain ⟨K,hK⟩ := (interiors (neg_neg_of_pos τ.property) y y).exists
  obtain ⟨c,hc,R,hR⟩ := h K hK.size
  refine ⟨c,R+c*(1+|y|),hc,fun x => ?_⟩
  have hx : |x-y| ≤ |x-y|^(1+η) + 1 := by
    rcases le_or_gt |x-y| 1 with hx|hx
    · linarith [rpow_nonneg (abs_nonneg (x-y)) (1+η)]
    have he := rpow_le_rpow_of_exponent_le hx.le (by linarith : (1:ℝ) ≤ 1+η)
    rw [rpow_one] at he
    linarith
  have hu := abs_add_le (x-y) y
  rw [sub_add_cancel] at hu
  rw [reverse_offer]
  change 0 + _ + _ ≤ _
  linarith only [hR hK x,mul_le_mul_of_nonneg_left (hu.trans (add_le_add_left hx _)) hc.le]

def wedgeLine (s t : ℝ) (hst : s < t) (h : FiniteWedge) (F : Passage) : Line where
  toFun := evolveWedge F h s t hst
  continuous_toFun := by
    unfold evolveWedge fieldAt
    fun_prop

@[fun_prop] theorem measurable_wedgeLine (s t : ℝ) (hst : s < t) (h : FiniteWedge) :
    Measurable (wedgeLine s t hst h) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro y
  change Measurable (fun F => evolveWedge F h s t hst y)
  unfold evolveWedge fieldAt
  exact Continuous.measurable (by fun_prop)

theorem wedge_limit (hp : Normalized σ P) (h : FiniteWedge) {f : ℕ → Line}
    (hn : ∀ n, NearZero (scale n) (f n))
    (hs : ∀ n, Sublinear (f n + perturbation Subtype.val h.height n)) (τ : Time) :
    ∀ᵐ F ∂(P : Measure Passage), ∀ y : ℝ,
      Tendsto (fun n => output τ (f n + perturbation Subtype.val h.height n) F y -
        offset Subtype.val h.height n) atTop
        (𝓝 (wedgeLine 0 τ.val τ.property h F y)) := by
  let : Nonempty h.sites := h.nonempty.to_subtype
  obtain ⟨η,hη,hF⟩ := hp.coercivity
  filter_upwards [hp.field.reversal.quasiMeasurePreserving.ae hF,Flat.good_ae hp] with F hK hg
  intro y
  obtain ⟨c,A,hc,hA⟩ := linear_loss hK hη τ y
  have he : wedgeLine 0 τ.val τ.property h F y =
      optimum Subtype.val h.height (offer τ (0,F) y) := by
    simp [wedgeLine,evolveWedge,optimum,offer,Finset.univ_eq_attach]
  rw [he]
  apply comparison hc hA (by fun_prop) Subtype.val_injective h.height hn
  intro n
  let g := f n + perturbation Subtype.val h.height n
  have ht (x : ℝ) : f n x + peaks Subtype.val h.height n x + offer τ (0,F) y x - n =
      offer τ (g,F) y x - offset Subtype.val h.height n := by
    simp only [offer, g, ContinuousMap.add_apply, ContinuousMap.zero_apply]
    linarith only [centered Subtype.val h.height n x]
  obtain ⟨⟨x,hx⟩,hu⟩ := (hg τ g (hs n)).maximizes y
  constructor
  · exact ⟨x,(ht x).trans (congrArg (· - offset Subtype.val h.height n) hx)⟩
  rintro _ ⟨x,rfl⟩
  exact (ht x).trans_le (sub_le_sub_right (hu (mem_range_self x)) _)

theorem Agreement.wedge (ha : Agreement σ P Q τ) (hp : Normalized σ P)
    (hq : Normalized σ Q) (hs : Flat.Growth σ) (h : FiniteWedge) :
    IdentDistrib (wedgeLine 0 τ.val τ.property h) (wedgeLine 0 τ.val τ.property h)
      (P : Measure Passage) (Q : Measure Passage) := by
  obtain ⟨f,hf⟩ := choose_inputs hp.brownian hs Subtype.val h.height ha.conditional
  exact limit_law (fun n => (hf n).2.2) (measurable_wedgeLine _ _ _ _)
    (wedge_limit hp h (fun n => (hf n).1) (fun n => (hf n).2.1) τ)
    (wedge_limit hq h (fun n => (hf n).1) (fun n => (hf n).2.1) τ)

theorem Agreement.wedge_at (hp : Normalized σ P) (hq : Normalized σ Q) (hs : Flat.Growth σ)
    {s t : ℝ} (hst : s < t) (ha : Agreement σ P Q ⟨t-s,sub_pos.mpr hst⟩)
    (h : FiniteWedge) :
    IdentDistrib (wedgeLine s t hst h) (wedgeLine s t hst h)
      (P : Measure Passage) (Q : Measure Passage) := by
  have he : wedgeLine s t hst h =
      wedgeLine 0 (t-s) (sub_pos.mpr hst) h ∘ shiftField 0 s := by
    ext F y
    simp [wedgeLine,evolveWedge,fieldAt,shiftField]
  have hm := measurable_wedgeLine 0 (t-s) (sub_pos.mpr hst) h
  have hu := measurable_wedgeLine s t hst h
  refine ⟨hu.aemeasurable,hu.aemeasurable,?_⟩
  have h₁ := hp.field.translations 0 s
  have h₂ := hq.field.translations 0 s
  rw [he,← Measure.map_map hm h₁.measurable,← Measure.map_map hm h₂.measurable,
    h₁.map_eq,h₂.map_eq]
  exact (ha.wedge hp hq hs h).map_eq

theorem transfer (hp : Normalized σ P) (hq : Normalized σ Q) (hs : Flat.Growth σ)
    (ha : ∀ τ, Agreement σ P Q τ) (hl : IsDLLaw Q) : IsDLLaw P := by
  refine ⟨hp.field.increments,hp.field.composition,?_⟩
  intro s t hst h m ξ hξ b
  have he := (ha _).wedge_at hp hq hs hst h
  have hm := measurable_cdf_event ξ b
  exact (congrArg ENNReal.toReal (he.measure_mem_eq hm)).trans (hl.2.2 s t hst h m ξ hξ b)

end

end KPZ.Transition
