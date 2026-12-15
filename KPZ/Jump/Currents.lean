module

public import KPZ.Jump.Uniform
public import KPZ.Response.IncrementBounds

@[expose] public section

namespace KPZ.Jump

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Comparison.Endpoint Set
open ProbabilityTheory Spatial

variable {F : Passage} {ν : FieldLaw} {σ : LineLaw} {τ : Time} {w : Pair} {f g : Line}
  {a b c d e l p q r s t u v x y z α β δ ε η : ℝ}
  {B C D H K L M N Q R U X Y Z : ℝ} {A T V : ℝ≥0} {i j n m k : ℕ}
open Response (NormBound)

theorem one_lip (hp : |p| ≤ 1) : LipschitzWith 2 (linearDrift p) :=
  linearDrift_lipschitz (hp.trans (by norm_num))

theorem zero_lip : LipschitzWith 2 (0:Line) := by
  simpa using one_lip (p := 0) (by norm_num)

theorem Nearby.change (h : Nearby τ d y w) (hf : LipschitzWith 2 f) (hg : LipschitzWith 2 g)
    (hx : ∀ x : ℝ, |x-y| ≤ d → f x - f y ≤ g x - g y + ε) :
    gain τ f y w ≤ gain τ g y w + ε := by
  obtain ⟨x,hu,he⟩ := (h f hf).2.1
  have hv := (h g hg).2.2 x
  simp only [TiltLaw.candidate,offer,addDrift,ContinuousMap.add_apply] at he hv
  linarith only [he,hv,hx x hu]

theorem Nearby.congr (h : Nearby τ d y w) (hf : LipschitzWith 2 f) (hg : LipschitzWith 2 g)
    (hx : ∀ x : ℝ, |x-y| ≤ d → f x - f y = g x - g y) :
    gain τ f y w = gain τ g y w :=
  le_antisymm (by simpa using h.change hf hg (ε := 0) (fun x hy => by rw [hx x hy,add_zero]))
    (by simpa using h.change hg hf (ε := 0) (fun x hy => by rw [hx x hy,add_zero]))

theorem Nearby.first (h : Nearby τ d a w) (hab : b-a = d) (hbc : b ≤ c)
    (hp : |p| ≤ 1) (hq : |q| ≤ 1) :
    gain τ (slope a b c p q) a w = gain τ (Drift.segment a b p) a w := by
  apply h.congr (slope_lip _ _ _ hp hq) (segment_lipschitz _ _ (hp.trans (by norm_num)))
  intro x hx
  have hx' : x ≤ b := by linarith only [hab,(abs_le.mp hx).2]
  have ha : a ≤ b := by linarith only [hab,(abs_nonneg _).trans hx]
  simp only [slope,ContinuousMap.add_apply,segment_left hbc hx' q,segment_left hbc ha q,
    add_sub_add_right_eq_sub]

theorem Nearby.last (h : Nearby τ d c w) (hab : a ≤ b) (hbc : c-b = d)
    (hp : |p| ≤ 1) (hq : |q| ≤ 1) :
    gain τ (slope a b c p q) c w = gain τ (Drift.segment b c q) c w := by
  apply h.congr (slope_lip _ _ _ hp hq) (segment_lipschitz _ _ (hq.trans (by norm_num)))
  intro x hx
  have hx' : b ≤ x := by linarith only [hbc,(abs_le.mp hx).1]
  have hc : b ≤ c := by linarith only [hbc,(abs_nonneg _).trans hx]
  simp only [slope,ContinuousMap.add_apply,segment_right hab hx' p,segment_right hab hc p,
    add_sub_add_left_eq_sub]

theorem segment_gap (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (p : ℝ) :
    Drift.segment a b p x - Drift.segment a b p y = p*(x-y) := by
  rw [segment_apply,segment_apply,max_eq_left hx.1,min_eq_left hx.2,max_eq_left hy.1,
    min_eq_left hy.2,← mul_sub,sub_sub_sub_cancel_right]

theorem slope_near (hab : b-a = d) (hbc : c-b = d)
    (hd : d ≤ 1) (hx : |x-b| ≤ d) :
    |slope a b c p q x - slope a b c p q b - (linearDrift p x - linearDrift p b)| ≤ |p-q| := by
  have hab' : a ≤ b := by linarith only [hab,(abs_nonneg _).trans hx]
  have hbc' : b ≤ c := by linarith only [hbc,(abs_nonneg _).trans hx]
  simp only [slope,ContinuousMap.add_apply,linearDrift_apply,add_sub_add_comm]
  rcases le_total x b with hh|hh
  · rw [segment_gap (show x ∈ Icc a b from ⟨by linarith only [hab,(abs_le.mp hx).1],hh⟩)
      (right_mem_Icc.mpr hab'),segment_left hbc' hh q]
    simp [mul_sub]
  rw [segment_gap (show x ∈ Icc b c from ⟨hh,by linarith only [hbc,(abs_le.mp hx).2]⟩)
    (left_mem_Icc.mpr hbc'),segment_right hab' hh p,sub_self,zero_add,← mul_sub,← sub_mul,
    abs_mul,abs_sub_comm q p]
  exact mul_le_of_le_one_right (abs_nonneg _) (hx.trans hd)

theorem Nearby.middle (h : Nearby τ d b w) (hab : b-a = d) (hbc : c-b = d)
    (hd : d ≤ 1) (hp : |p| ≤ 1) (hq : |q| ≤ 1) :
    |clip (gain τ (slope a b c p q) b w) - gain τ (linearDrift p) b w| ≤ |p-q| := by
  have hg := slope_lip a b c hp hq
  have h₁ := one_lip hp
  rw [clip_eq (h _ hg).1,abs_le]
  constructor
  · have he := h.change h₁ hg (ε := |p-q|) (fun x hx => by
      linarith only [(abs_le.mp (slope_near (p:=p) (q:=q) hab hbc hd hx)).1])
    linarith only [he]
  have he := h.change hg h₁ (ε := |p-q|) (fun x hx => by
    linarith only [(abs_le.mp (slope_near (p:=p) (q:=q) hab hbc hd hx)).2])
  linarith only [he]

theorem Uniform.mean (h : Uniform σ ν τ d δ K) (hp : |p| ≤ 1) (y : ℝ) :
    (∫ w, gain τ (linearDrift p) y w ∂(σ.prod ν : Measure Pair)) = τ.val*(p^2/4) := by
  rw [← h.normal.current τ p,← sub_eq_zero,← integral_sub
    ((h.norm y _ (one_lip hp)).finite.integrable (by norm_num))
    ((h.norm 0 _ (one_lip hp)).finite.integrable (by norm_num))]
  have hm := h.normal.stationary τ p
  have hi : MeasurePreserving Prod.fst (σ.prod ν : Measure Pair) σ := measurePreserving_fst
  let E (f : Line) := f y
  have he : Integrable E (σ : Measure Line) := (h.normal.brownian.gaussian.hasGaussianLaw_eval _).integrable
  have hc : Measurable E := (continuous_eval_const y).measurable
  have hz (w : Pair) :
      gain τ (linearDrift p) y w - gain τ (linearDrift p) 0 w =
      E (TiltLaw.advance τ p w) - E w.1 + w.1 0 := by
    simp [E,gain,TiltLaw.advance,TiltLaw.output]
    ring
  have hv : Integrable (fun w : Pair => w.1 0) (σ.prod ν : Measure Pair) :=
    hi.integrable_comp_of_integrable (h.normal.brownian.gaussian.hasGaussianLaw_eval _).integrable
  simp_rw [hz]
  have h₁ := hm.integrable_comp_of_integrable he
  have h₂ := hi.integrable_comp_of_integrable he
  have h₃ : Integrable (fun w : Pair => E (TiltLaw.advance τ p w) - E w.1)
      (σ.prod ν : Measure Pair) := h₁.sub h₂
  simp only [Function.comp_def] at h₁ h₂
  rw [integral_add h₃ hv,integral_sub h₁ h₂,mean_map hm hc,mean_map hi hc,sub_self,zero_add]
  exact (mean_map hi (continuous_eval_const (F := Line) 0).measurable).trans
    (h.normal.brownian.centered 0)

end
end KPZ.Jump
