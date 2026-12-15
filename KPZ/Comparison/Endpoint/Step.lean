module

public import KPZ.Comparison.Endpoint.Windows

@[expose] public section

namespace KPZ.Comparison.Endpoint

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals

variable {b : Bool} {M T t u : ℝ≥0} {x y z : ℤ} {ω η ξ : Slice}
  {A C D H P α c E F G a p q δ r : ℝ}

def CutStep (K : ℝ≥0) (D H B p r : ℝ) (t : ℝ≥0) :=
  ∀ T ≥ t, ∀ z : ℤ, |(z : ℝ)| ≤ D*spatialWidth T → ∀ (b : Bool) (a : ℝ),
    Except process (B*exp (-r)) (fun ρ =>
      (K*t ≤ T → Confined b a T (K*t) z (H*(3/2)*r^p) ρ) →
      Confined b a T t z (H*r^p) ρ)

theorem cut_step (hc : 0 < c) (ht : 0 < t) (hM : maxSpeed ≤ M)
    (hgap : GapEstimate M A α (lowerFactor c))
    (hw : 4*A*maxSpeed*angularWidth ((M+1)*t) ≤ angularWidth t)
    (hC : 0 < C) (hp : 0 < p) (hr : 1 ≤ r)
    (h : ∀ s : ℝ≥0, t ≤ s → Panels s c α D C p r)
    (hG : G = (2*((M:ℝ)+1)+1)*C+1) (hH : H = 4*(1+2*G/lowerFactor c)) :
    CutStep (M+1) D H (3*C) p r t := by
  intro T hT z hz b a
  have hM' : 1 ≤ M := by exact_mod_cast maxSpeed_one.trans hM
  have hK : 1 ≤ M+1 := by simp
  have h₀ := zero_lt_one.trans_le hr
  have h₁ := one_le_rpow hr hp.le
  have hG' : 0 < G := by rw [hG]; positivity
  have hd := lowerFactor_pos hc
  have hH' : 0 < H := by rw [hH]; positivity
  have hb : 1+2*(G*r^p)/lowerFactor c ≤ H*r^p/4 := by
    rw [hH,show 2*(G*r^p)/lowerFactor c =
      2*G/lowerFactor c*r^p by ring]
    linarith only [h₁]
  rcases le_or_gt ((M+1)*t) T with hl|hl
  · have h₂ := ((h _ le_rfl b).1.pull (piece_law b a t)).and
      ((((h _ (le_mul_of_one_le_left ht.le hM') b).1).pull (piece_law b (a+t) (M*t))).and
        ((h _ (le_mul_of_one_le_left ht.le hK) b).1.pull (piece_law b a ((M+1)*t))))
    have he := error_sum ht hM' hC hr p
    have hs : slabError C p r t + slabError C p r (M*t) + slabError C p r ((M+1)*t) +
        beta t ≤ G*r^p * beta t := by
      rw [hG]
      linarith only [he,mul_le_mul_of_nonneg_right h₁ (beta_pos t).le,
        show 0 < C*r^p*beta t by have := beta_pos t; positivity]
    apply (h₂.mono (by ring_nf; exact le_rfl : _ ≤ 3*C*exp (-r))).eventually
    filter_upwards [Confined.descend ht hl hM hc hgap hw (by positivity) hs b a z (H*(3/2)*r^p)]
      with ρ he
    rintro ⟨ht,hm,hk⟩ hf
    exact (he ht hm hk (hf hl)).mono (by linarith only [hb])
  · apply (base_cut hc ht hT hK hl.le hC hr (h _ le_rfl) (h _ hT) b a hz).imp
    intro ρ hh _
    apply hh.mono
    have h₂ : 2*(↑(M+1):ℝ)*C*r^p+C*r^p+1 ≤ 2*(G*r^p) := by
      rw [NNReal.coe_add,NNReal.coe_one]
      have hh : 2*((M:ℝ)+1)*C*r^p+C*r^p+1 ≤ G*r^p := by rw [hG]; linarith only [h₁]
      linarith only [hh,hG',show 0 < G*r^p by positivity]
    linarith only [hb,div_le_div_of_nonneg_right h₂ hd.le,show 0 < H*r^p by positivity]

theorem Hypotheses.cut_step (h : Hypotheses) (hD : 1 ≤ D) :
    ∃ K : ℝ≥0, 1 < K ∧ ∃ H B p δ : ℝ,
      0 < H ∧ 0 < B ∧ 0 < p ∧ 0 < δ ∧ ∀ᶠ t : ℝ≥0 in atTop,
      ∀ r : ℝ, 1 ≤ r → r ≤ (t:ℝ)^δ → CutStep K D H B p r t := by
  obtain ⟨c,hc,hu⟩ := h.uniform
  obtain ⟨M,hM,A,α,hα,hα',hg,hw⟩ := large_cut h.angle h.loss hc
  obtain ⟨C,p,δ,hC,hp,hδ,hh⟩ := h.panels hu hD hα hα'
  let G := (2*((M:ℝ)+1)+1)*C+1
  have hh₀ := lowerFactor_pos hc
  have hm := NNReal.coe_pos.mp (maxSpeed_pos.trans_le hM)
  refine ⟨M+1,by simpa,4*(1+2*G/lowerFactor c),3*C,p,δ,by unfold G; positivity,
    by positivity,hp,hδ,?_⟩
  filter_upwards [hw,hh,eventually_gt_atTop 0] with t hw hh ht r hr hr'
  exact Endpoint.cut_step hc ht hM hg hw hC hp hr (hh r hr hr') rfl rfl

end
end KPZ.Comparison.Endpoint
