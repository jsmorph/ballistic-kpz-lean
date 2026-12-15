module

public import KPZ.Transition.Wedges

@[expose] public section

namespace KPZ.Transition

open MeasureTheory ProbabilityTheory Filter Topology
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Set
noncomputable section

variable {σ : LineLaw} {P Q : FieldLaw} {τ : Time}

open Flat (NearZero scale)

theorem flat_limit (hp : Normalized σ P) {f : ℕ → Line} (hs : ∀ n, Sublinear (f n))
    (hn : ∀ n, NearZero (scale n) (f n)) (τ : Time) :
    ∀ᵐ F ∂(P : Measure Passage), ∀ y : ℝ,
      Tendsto (fun n => output τ (f n) F y) atTop (𝓝 (output τ 0 F y)) := by
  obtain ⟨η,hη,hF⟩ := hp.coercivity
  filter_upwards [hp.field.reversal.quasiMeasurePreserving.ae hF,Flat.good_ae hp] with F hK hg
  intro y
  obtain ⟨c,A,hc,hA⟩ := linear_loss hK hη τ y
  obtain ⟨⟨a,ha⟩,hu⟩ := (hg τ _ sublinear_zero).maximizes y
  let B := 1+(A-output τ 0 F y)/c
  have hB : 1+|a| ≤ B := by
    have hb := hA a
    rw [ha] at hb
    unfold B output
    exact add_le_add_right ((le_div_iff₀ hc).mpr (by linarith)) _
  have ht := Flat.scale_limit.mul_const B
  rw [zero_mul] at ht
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [ht.eventually_lt_const hε,Flat.scale_limit.eventually_lt_const hc] with n hn' hd
  obtain ⟨⟨x,hx⟩,hl⟩ := (hg τ _ (hs n)).maximizes y
  have hshift (v) : offer τ (f n,F) y v = f n v + offer τ (0,F) y v := by simp [offer]
  have hv := hl (mem_range_self a)
  rw [hshift,ha] at hv
  rw [hshift] at hx
  rw [Real.dist_eq]
  refine lt_of_le_of_lt ?_ hn'
  rw [abs_sub_le_iff]
  constructor
  · have h₁ := mul_le_mul_of_nonneg_left (hu (mem_range_self x)) (sub_nonneg.mpr hd.le)
    have h₂ := mul_le_mul_of_nonneg_left (hA x) (Flat.scale_pos n).le
    have h₃ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hn n x)) hc.le
    unfold B output
    rw [mul_add,mul_one,← mul_div_assoc,← sub_le_iff_le_add',le_div_iff₀ hc]
    linarith only [h₁,h₂,h₃,congrArg (· * c) hx]
  · refine le_trans ?_ ((hn n a).trans (mul_le_mul_of_nonneg_left hB (Flat.scale_pos n).le))
    unfold output
    linarith only [hv,neg_le_abs (f n a)]

theorem Agreement.flat (ha : Agreement σ P Q τ) (hp : Normalized σ P)
    (hq : Normalized σ Q) (hs : Flat.Growth σ) :
    IdentDistrib (output τ 0) (output τ 0) (P : Measure Passage) (Q : Measure Passage) := by
  choose f hf hn using fun n => Flat.small_ball hp.brownian hs (hs.and ha.conditional) (Flat.scale_pos n)
  refine limit_law (c := fun _ => 0) (fun n => (hf n).2) (measurable_output _ _) ?_ ?_
  · simpa only [sub_zero] using flat_limit hp (fun n => (hf n).1) hn τ
  · simpa only [sub_zero] using flat_limit hq (fun n => (hf n).1) hn τ

end

end KPZ.Transition
