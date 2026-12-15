module

public import KPZ.Flat.Conditional

@[expose] public section

namespace KPZ.Flat

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Set

variable {τ : Time} {F : Passage} {η ε : ℝ} {f : Line}

theorem maximizing (h : Free.Coercive η (Laws.reverseField F)) (hη : 0 < η)
    (hf : Sublinear f) (τ : Time) :
    IsGreatest (range (offer τ (f,F) 0)) (output τ f F) :=
  (Profiles.localize (p₁ := (f,F)) τ h hη hf).maximizes 0

theorem linear_loss (h : Free.Coercive η (Laws.reverseField F)) (hη : 0 < η)
    (τ : Time) : ∃ c A : ℝ, 0 < c ∧ ∀ x, offer τ (0,F) 0 x + c*|x| ≤ A := by
  obtain ⟨K,hK⟩ := (interiors (neg_neg_of_pos τ.property) 0 0).exists
  obtain ⟨c,hc,R,hR⟩ := h K hK.size
  refine ⟨c,R+c,hc,fun x => ?_⟩
  have hx : |x| ≤ |x|^(1+η) + 1 := by
    rcases le_or_gt |x| 1 with hx|hx
    · linarith [rpow_nonneg (abs_nonneg x) (1+η)]
    have he := rpow_le_rpow_of_exponent_le hx.le (by linarith : (1:ℝ) ≤ 1+η)
    rw [rpow_one] at he
    linarith
  have hz := hR hK x
  rw [sub_zero] at hz
  rw [reverse_offer]
  change 0 + _ + _ ≤ _
  linarith [mul_le_mul_of_nonneg_left hx hc.le]

theorem offer_shift (τ : Time) (f : Line) (F : Passage) (x : ℝ) :
    offer τ (f,F) 0 x = f x + offer τ (0,F) 0 x := by simp [offer]

theorem output_control (h : Free.Coercive η (Laws.reverseField F)) (hη : 0 < η)
    (τ : Time) : ∃ c B : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 ≤ δ → δ ≤ c →
      ∀ f : Line, Sublinear f → NearZero δ f →
        |output τ f F - output τ 0 F| ≤ δ*B := by
  obtain ⟨c,A,hc,hA⟩ := linear_loss h hη τ
  obtain ⟨⟨y,hy⟩,hu⟩ := maximizing h hη sublinear_zero τ
  have hb := hA y
  rw [hy] at hb
  let B := 1+(A-output τ 0 F)/c
  refine ⟨c,B,hc,fun δ hδ hd f hf hn => ?_⟩
  obtain ⟨⟨x,hx⟩,hl⟩ := maximizing h hη hf τ
  have ht := hu (mem_range_self x)
  have ht' := hl (mem_range_self y)
  rw [offer_shift] at hx
  rw [offer_shift,hy] at ht'
  rw [abs_sub_le_iff]
  constructor
  · have h₁ := mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hd)
    have h₂ := mul_le_mul_of_nonneg_left (hA x) hδ
    have h₃ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hn x)) hc.le
    unfold B
    rw [mul_add,mul_one,← mul_div_assoc,← sub_le_iff_le_add',le_div_iff₀ hc]
    linarith only [h₁,h₂,h₃,congrArg (· * c) hx]
  · have hB : 1+|y| ≤ B := add_le_add_right ((le_div_iff₀ hc).mpr (by linarith)) _
    exact (show output τ 0 F - output τ f F ≤ |f y| by linarith [neg_le_abs (f y)]).trans
      ((hn y).trans (mul_le_mul_of_nonneg_left hB hδ))

variable {σ : LineLaw} {P Q : FieldLaw}

def scale (n : ℕ) : ℝ := 1/(n+1:ℝ)

theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

theorem scale_limit : Tendsto scale atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem limit_at_zero (h : Normalized σ P) {f : ℕ → Line}
    (hf : ∀ n, Sublinear (f n)) (hd : ∀ n, NearZero (scale n) (f n)) (τ : Time) :
    TendstoInDistribution (fun n => output τ (f n)) atTop (output τ 0)
      (fun _ => (P : Measure Passage)) P := by
  refine (tendstoInMeasure_of_tendsto_ae
    (fun n => (measurable_output τ (f n)).aestronglyMeasurable) ?_).tendstoInDistribution
      (fun n => (measurable_output _ _).aemeasurable)
  obtain ⟨η,hη,hF⟩ := h.coercivity
  filter_upwards [h.field.reversal.quasiMeasurePreserving.ae hF] with F hK
  obtain ⟨c,B,hc,hb⟩ := output_control hK hη τ
  have ht := scale_limit.mul_const B
  rw [zero_mul] at ht
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [ht.eventually_lt_const hε,scale_limit.eventually_lt_const hc] with n hn hd'
  rw [Real.dist_eq]
  exact (hb _ (scale_pos n).le hd'.le _ (hf n) (hd n)).trans_lt hn

theorem Agreement.at_zero (ha : Agreement σ P Q τ)
    (hp : Normalized σ P) (hq : Normalized σ Q)
    (hs : ∀ᵐ f ∂(σ : Measure Line), Sublinear f) :
    IdentDistrib (output τ 0) (output τ 0) (P : Measure Passage) (Q : Measure Passage) := by
  choose f hf hd using fun n => small_ball hp.brownian hs (hs.and ha.conditional) (scale_pos n)
  have ht := limit_at_zero hp (fun n => (hf n).1) hd τ
  have hu := limit_at_zero hq (fun n => (hf n).1) hd τ
  have he := tendsto_nhds_unique_of_eventuallyEq ht.tendsto hu.tendsto
    (Eventually.of_forall fun n => Subtype.ext (hf n).2.map_eq)
  exact ⟨(measurable_output _ _).aemeasurable,(measurable_output _ _).aemeasurable,
    congrArg ProbabilityMeasure.toMeasure he⟩

end
end KPZ.Flat
