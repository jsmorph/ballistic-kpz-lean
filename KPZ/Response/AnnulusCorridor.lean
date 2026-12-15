module

public import KPZ.Response.AnnulusConfine

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Annulus

open Calibration Fields Comparison.Endpoint Comparison.Shape Comparison.Motion

open Band

variable {g : Ratio} {r : ℝ≥0} {x i j k : ℤ} {C p R M D Y Q a b : ℝ}
    {S : Set ℝ} {y : Input} {Z : Zone}

structure Zone.Corridor (Z : Zone) (r : ℝ≥0) (R M Q : ℝ) (y : Input) : Prop where
  sample : Sampled Z.S y
  child : Z.Passage r R M y
  links : Z.Passage r (max 4 M) Q y
  cap : ∀ ⦃a b⦄, Z.Span a b → ∀ ⦃i w⦄, distanceAt r Z.c i ≤ M →
    Segment (read y a b) i w → earned a b w ≤ Q*beta r

theorem Zone.Passage.mono (h : Z.Passage r R M y) (hQ : M ≤ Q) : Z.Passage r R Q y := by
  intro a b hs ht i j hi hj
  obtain ⟨h₁,h₂,h₃⟩ := h hs ht hi hj
  exact ⟨h₁,h₂.trans (mul_le_mul_of_nonneg_right hQ (beta_pos _).le),
    fun _ hw he hc _ hv => (h₃ hw he hc hv).trans hQ⟩

theorem Ratio.corridor (g : Ratio) (hC : 1 ≤ C) (hp : 1 ≤ p) (hY : 1 ≤ Y) (hR : 1 ≤ R) :
    ∃ M Q : ℝ, 1 ≤ M ∧ 4 ≤ Q ∧ ∀ᶠ r : ℝ≥0 in atTop, ∀ {S : Set ℝ} {t : ℝ} {x : ℤ} {y : Input},
      (g.zone S r t x).Control g.ε C p Y y → Sampled S y →
        (g.zone S r t x).Corridor r R M Q y := by
  obtain ⟨M,hM,hm⟩ := g.passage hC hp hY hR
  obtain ⟨D,_,hd⟩ := g.passage hC hp hY (hM.trans (le_max_right 4 M))
  obtain ⟨E,hE,he⟩ := Zone.lower (g.step.small.trans (by norm_num)) hC hp hY
    (zero_le_one.trans hM)
  let Q := max 4 (max D (E*(g.K:ℝ)^2))
  refine ⟨M,Q,hM,le_max_left _ _,?_⟩
  filter_upwards [hm,hd,eventually_ge_atTop 1] with r h₁ h₂ hr S t x y h hy
  refine ⟨hy,h₁ h hy,(h₂ h hy).mono ((le_max_left _ _).trans (le_max_right _ _)),?_⟩
  intro a b hs i w hi hw
  have hr' := zero_lt_one.trans_le hr
  have h₃ := he (hr.trans (g.total r)) (g.horizon _ _ _ _) h hy
  have h₄ := h₃ hs.left hs.right hs.start hs.time.le hs.stop
    (.inl ((distanceAt_mono hr' (g.total r) x i).trans hi)) hw rfl
  have h₅ := cone_half.bill_nonneg (g.zone S r t x).n.coe_nonneg ((endpoint i w:ℝ)-i)
  apply (show earned a b w ≤ E*beta (g.K*(g.K*r)) by
    simp only [zone] at h₄ h₅
    linarith only [h₄,h₅]).trans
  refine (mul_le_mul_of_nonneg_left (g.outer_bounds hr').1 (zero_le_one.trans hE)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (beta_pos _).le

theorem mem_width (hr : 0 < r) (h : distanceAt r x i ≤ Q) :
    i ∈ window x ⌈Q*spatialWidth r⌉₊ :=
  mem_window_of_real (((div_le_iff₀ (spatialWidth_pos hr)).mp h).trans (Nat.le_ceil _))

theorem frame_outer (hr : 0 < r) (hi : j ∈ (frame Q r i x).B) :
    distanceAt r x j ≤ 4 :=
  (div_le_iff₀ (spatialWidth_pos hr)).mpr (outer_bound (spatialWidth_pos hr).le x hi)

theorem frame_fits (hr : 0 < r) (hQ : 4 ≤ Q) :
    (frame Q r i x).B ⊆ (frame Q r i x).D :=
  fun _ hi => mem_width hr ((frame_outer hr hi).trans hQ)

theorem Zone.Corridor.connect (h : Z.Corridor r R M Q y) (hr : 0 < r)
    (hs : Z.Span a b) (ht : (r:ℝ) ≤ b-a)
    (hi : distanceAt r Z.c i ≤ max 4 M) (hj : distanceAt r Z.c j ≤ max 4 M) :
    Coarse.Connects y (Q*beta r) (window Z.c ⌈Q*spatialWidth r⌉₊) a b i j := by
  obtain ⟨h₁,h₂,h₃⟩ := h.links hs ht hi hj
  obtain ⟨w,hw,he,hc⟩ := h.sample.best hs.left hs.right hs.time.le h₁
  refine ⟨w,hw,he,inside.of_visits (fun _ hv => mem_width hr (h₃ hw he ?_ hv)),?_⟩
  · linarith only [hc,beta_pos r]
  linarith only [hc,h₂]

theorem Ratio.frame_inside (g : Ratio) (Q : ℝ) (r : ℝ≥0) (i x : ℤ) :
    (i:ℝ)-g.K*(r:ℝ) ≤ (frame Q r i x).low ∧ (frame Q r i x).top ≤ (i:ℝ)-r := by
  simp only [frame,Coarse.Frame.low,Coarse.Frame.top]
  constructor <;> linarith only [(r).coe_nonneg,mul_le_mul_of_nonneg_right g.size r.coe_nonneg]

theorem Ratio.child_span (g : Ratio) (hr : 0 < r)
    (ha : (i:ℝ)-g.K*(r:ℝ) ∈ S) (hb : (i:ℝ)-r ∈ S) :
    (g.zone S r i x).Span ((i:ℝ)-g.K*(r:ℝ)) ((i:ℝ)-r) := by
  have h₁ := NNReal.coe_pos.mpr hr
  have h₂ := mul_le_mul_of_nonneg_right g.size h₁.le
  have h₃ := mul_le_mul_of_nonneg_right g.size (by positivity : 0 ≤ (g.K:ℝ)*r)
  refine ⟨ha,hb,?_,by linarith only [h₁,h₂],le_rfl⟩
  simp only [zone]
  linarith only [h₁,h₂,h₃]

theorem Ratio.frame_span {N : ℝ} (g : Ratio) (hr : 0 < r)
    (hf : (frame Q r i x).Ready S N) :
    (g.zone S r i x).Span (frame Q r i x).low (frame Q r i x).top := by
  refine ⟨hf.start,hf.finish,?_,?_,(g.frame_inside Q r i x).2⟩
  · apply le_trans _ (g.frame_inside Q r i x).1
    have hh := (NNReal.coe_le_coe.mpr (g.le (g.K*r)))
    simp only [NNReal.coe_mul,NNReal.coe_natCast] at hh
    exact sub_le_sub_left hh _
  simp only [Coarse.Frame.low,Coarse.Frame.top,frame]
  linarith only [NNReal.coe_pos.mpr hr]

theorem Zone.Corridor.frame_links {N : ℝ} {o : ℤ}
    (h : (g.zone S r i x).Corridor r R M Q y) (hr : 0 < r)
    (hf : (frame Q r i x).Ready S N)
    (hj : distanceAt r x j ≤ M) (ho : distanceAt r x o ≤ M) :
    Coarse.Links (frame Q r i x) S y (Q*beta r) j o := by
  intro a ha hu hv k hk
  have hs := g.frame_span hr hf
  have h₁ : (r:ℝ) ≤ a-(frame Q r i x).low := by
    simp only [Coarse.Frame.low,frame] at hu ⊢
    linarith only [hu,r.coe_nonneg]
  have h₂ : (r:ℝ) ≤ (frame Q r i x).top-a := by
    simp only [Coarse.Frame.top,frame] at hv ⊢
    linarith only [hv,r.coe_nonneg]
  have h₃ := sub_pos.mp ((NNReal.coe_pos.mpr hr).trans_le h₁)
  have h₄ := sub_pos.mp ((NNReal.coe_pos.mpr hr).trans_le h₂)
  have h₅ := (frame_outer hr hk).trans (le_max_left _ M)
  exact ⟨h.connect hr ⟨hf.start,ha,hs.start,h₃,h₄.le.trans hs.stop⟩ h₁
    (hj.trans (le_max_right _ _)) h₅,
    h.connect hr ⟨ha,hf.finish,hs.start.trans h₃.le,h₄,hs.stop⟩ h₂
      h₅ (ho.trans (le_max_right _ _))⟩

end Annulus

end Coordinates

end Response

end
end KPZ
