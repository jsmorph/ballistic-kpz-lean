module

public import KPZ.Comparison.Motion.Contract

@[expose] public section

namespace KPZ.Comparison.Motion

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals Endpoint Shape

variable {q r z x y p v w b α ε η δ D M A H C R K L U E B P F G : ℝ} {t h T n s : ℝ≥0}
  {i j k o : ℤ} {ω : Slice} {ρ : Timeline} {S : Set ℝ} {a d e f g u : ℝ}
  {V : Set ℝ} {s₀ t₀ Δ : ℝ} {X Y : ℤ}

def Radial (q L : ℝ) := ∀ t : ℝ≥0, 1 ≤ t → ∀ z, |z|/spatialWidth t ≤ L*(1+bill q t z/beta t)

theorem Radial.bound (h : Radial q L) (hL : 1 ≤ L) (ht : 1 ≤ t)
    (hR : 1 ≤ R) (hp : 0 < p) (hb : bill q t z ≤ D*R^p*beta t) :
    |z| ≤ L*(1+D)*R^p*spatialWidth t := by
  have hw := spatialWidth_pos (zero_lt_one.trans_le ht)
  have h₁ := (div_le_iff₀ (beta_pos t)).mpr hb
  apply (div_le_iff₀ hw).mp
  refine (h t ht z).trans ?_
  linarith only [mul_le_mul_of_nonneg_left h₁ (zero_le_one.trans hL),
    le_mul_of_one_le_right (zero_le_one.trans hL) (one_le_rpow hR hp.le)]

theorem speed_iff (ht : 0 < t) : |x| ≤ F*spatialWidth t ↔ |x/t| ≤ F*angularWidth t := by
  rw [abs_div,abs_of_pos (NNReal.coe_pos.mpr ht),div_le_iff₀ (NNReal.coe_pos.mpr ht),
    spatialWidth,mul_assoc,mul_comm (angularWidth t)]

theorem Expansion.duration_eq {hx : Portion S a d e f i o j k Δ ρ} (g : Expansion K hx) :
    (duration g.start g.finish : ℝ) = K*duration e f := by
  rw [Endpoint.span g.parent.time.le,Endpoint.span hx.time.le,g.length]

theorem Expansion.parent_long {hx : Portion S a d e f i o j k Δ ρ} (g : Expansion K hx)
    (hK : 2 ≤ K) : duration e f ≤ duration g.start g.finish := by
  rw [← NNReal.coe_le_coe,g.duration_eq]
  exact le_mul_of_one_le_left (duration e f).coe_nonneg (by linarith)

theorem Expansion.descend {hx : Portion S a d e f i o j k Δ ρ}
    (g : Expansion K hx) (hs : Step q B K ε) (h : Region q ε A C p H S n r ρ)
    (hp : Problem S n A a d i o ρ) (ht : 1 ≤ duration e f) (hΔ : Allowance n (duration e f) r Δ)
    (hl : Radial q L) (hL : 1 ≤ L) (hF : L*(1+4*(3*C*K+1)) ≤ F)
    (hR : bracket n (duration e f) r ≤ R)
    (hw : B*angularWidth (duration g.start g.finish) ≤ angularWidth (duration e f))
    (hq : B*(F*R^p)*angularWidth (duration e f) ≤ q)
    (hu : |(g.y:ℝ)-g.x| ≤ F*R^p*spatialWidth (duration g.start g.finish)) :
    |(k:ℝ)-j| ≤ F*R^p*spatialWidth (duration e f) := by
  have hc := zero_lt_one.trans_le h.constant
  have hk := zero_lt_two.trans_le hs.ratio
  have hB := zero_lt_two.trans_le hs.factor
  have hp' := zero_lt_one.trans_le h.power
  have hr := h.tail.trans (bracket_ge n (duration e f) r)
  have hR' := zero_lt_one.trans_le (hr.trans hR)
  have ht' := zero_lt_one.trans_le ht
  have hF' : 0 < F :=
    lt_of_lt_of_le (by have := zero_lt_one.trans_le hL; positivity) hF
  have hv := (speed_iff (span_pos g.parent.time)).mp hu
  rw [Endpoint.span g.parent.time.le] at hv
  have h₀ := mul_le_mul_of_nonneg_left hv hB.le
  have h₁ := angularWidth_antitone ht' (g.parent_long hs.ratio)
  have h₂ : B*|((g.y:ℝ)-g.x)/(g.finish-g.start)| ≤ q :=
    h₀.trans (by rw [← mul_assoc]; exact
      (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans hq)
  rcases le_total |((k:ℝ)-j)/(f-e)| (B*|((g.y:ℝ)-g.x)/(g.finish-g.start)|) with hv'|hv'
  · rw [speed_iff ht',Endpoint.span hx.time.le]
    linarith only [hv',h₀,mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ F*R^p)]
  have h₃ := g.bill_bound hs h hp ht hΔ h₂ hv'
  rw [← Endpoint.span hx.time.le] at h₃
  have h₄ : bill q (duration e f) ((k:ℝ)-j) ≤ 4*(3*C*K+1)*R^p*beta (duration e f) := by
    apply h₃.trans
    unfold costScale
    rw [← mul_assoc]
    have := beta_pos (duration e f)
    have := zero_lt_one.trans_le hr
    gcongr
  exact (hl.bound hL ht (hr.trans hR) hp' h₄).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hF (by positivity))
      (spatialWidth_pos ht').le)

end
end KPZ.Comparison.Motion
