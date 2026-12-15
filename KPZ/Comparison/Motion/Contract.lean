module

public import KPZ.Comparison.Motion.Region

@[expose] public section

namespace KPZ.Comparison.Motion

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals Endpoint Shape

variable {q r z x y p v w b α ε η δ D M A H C R K L U E B P F G : ℝ} {t h T n s : ℝ≥0}
  {i j k o : ℤ} {ω : Slice} {ρ : Timeline} {S : Set ℝ} {a d e f g u : ℝ}
  {V : Set ℝ} {s₀ t₀ Δ : ℝ} {X Y : ℤ}

theorem Expansion.bill_bound {hx : Portion S a d e f i o j k Δ ρ} (g : Expansion K hx)
    (hs : Step q B K ε) (h : Region q ε A C p H S n r ρ) (hp : Problem S n A a d i o ρ)
    (ht : 1 ≤ duration e f) (hΔ : Δ ≤ beta (duration e f))
    (hm : B*|((g.y:ℝ)-g.x)/(g.finish-g.start)| ≤ q)
    (hz : B*|((g.y:ℝ)-g.x)/(g.finish-g.start)| ≤ |((k:ℝ)-j)/(f-e)|) :
    bill q (f-e) ((k:ℝ)-j) ≤ 4*(3*C*K+1)*costScale n (duration e f) r p := by
  have hK := hs.ratio
  have hB := hs.factor
  have he := hx.time
  have hd : spanScale e f = duration e f := max_eq_right ht
  have hΔ' : Δ ≤ beta (spanScale e f) := by rwa [hd]
  obtain ⟨hj,hk⟩ := h.sites hp hx hΔ'
  have h₀ := hΔ'.trans (beta_twice (zero_lt_one.trans_le h.horizon)
    (spanScale_pos _ _) ((hx.slab hp).bound h.horizon))
  have h₁ := (g.parent.sites hp h.coherent h.localized h₀).1
  have h₂ := Endpoint.span hx.time.le
  have h₃ : f-e ≤ g.finish-g.start-(f-e) := by
    linarith only [g.length,mul_le_mul_of_nonneg_right hK (sub_nonneg.mpr he.le)]
  have h₄ : Near n (H*r^p) g.u ∨ Near n (H*r^p) g.v := by
    rcases g.attached with h₄|h₄
    · exact .inl (by rwa [h₄])
    exact .inr (by rwa [h₄])
  obtain ⟨_,hc⟩ := h.larger ht (hx.slab hp) (Or.inl hj : _ ∨ Near n (H*r^p) k)
    h₂.le (show f-e ≤ K*duration e f by rw [h₂]; linarith only [h₃,he,g.length])
  obtain ⟨_,hl⟩ := h.larger ht (hp.sub g.left g.right g.before g.time g.after) h₄
    (by linarith only [h₂,h₃,g.span]) (show g.last-g.first ≤ K*duration e f by
      rw [h₂]; linarith only [g.length,g.span,he])
  obtain ⟨_,hu⟩ := h.larger ht (g.parent.slab hp) (Or.inl h₁ : _ ∨ Near n (H*r^p) g.y)
    (by linarith only [h₂,h₃,he]) (show g.finish-g.start ≤ K*duration e f by rw [h₂,g.length])
  have hq' : |(g.y:ℝ)-g.x| ≤ q*duration g.start g.finish := by
    rw [Endpoint.span g.parent.time.le,← div_le_iff₀ (sub_pos.mpr g.parent.time),
      ← abs_of_pos (sub_pos.mpr g.parent.time),← abs_div]
    exact (le_mul_of_one_le_left (abs_nonneg _) (by linarith : 1 ≤ B)).trans hm
  have hb := hu.upper hq'
  have hv := hl.lower g.rest
  have hw := hc.lower hx.path
  rw [Endpoint.span g.parent.time.le] at hb
  rw [Endpoint.span g.time.le,g.span,g.diff] at hv
  rw [h₂] at hw
  have hp' := zero_lt_one.trans_le h.power
  have hΔ'' := hΔ.trans (le_mul_of_one_le_left (beta_pos _).le
    (one_le_rpow (h.tail.trans (bracket_ge n (duration e f) r)) hp'.le))
  change Δ ≤ costScale n (duration e f) r p at hΔ''
  have hg := hs.gap (sub_pos.mpr he) g.length hm hz
  have h₅ := g.price
  unfold passage at h₅
  linarith only [hg,hb,hv,hw,hΔ'',h₅]

end
end KPZ.Comparison.Motion
