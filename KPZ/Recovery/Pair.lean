module

public import KPZ.Separation.Periods
public import KPZ.Recovery.Attainable
public import KPZ.Recovery.Rounding

@[expose] public section

namespace KPZ.Recovery

open MeasureTheory Set Filter Penalty Road Local Junction Tests Realize
open scoped Classical
noncomputable section

variable {c : Setup} {M n T j P Λ : ℕ} {s u w ξ δ z D : ℝ}

open Hull Topology Separation
variable {d : Setup} {B : ComparisonBounds} {p : PeriodPair} {ε : ℝ}

structure Frames (s : ℝ) (B : ComparisonBounds) (p : PeriodPair) (c d : Setup) : Prop where
  earlyΛ : c.Λ = p.Λ
  early : c.f = frame c.Λ s p.n p.w
  earlyβ : c.β = (1+s)*p.β
  lateΛ : d.Λ = p.Λ
  late : d.f = frame d.Λ s p.n' p.w'
  lateβ : d.β = (B.C+1)*p.β

theorem setup_exists {β : ℝ} (hΛ : 0 < Λ) (hs : Parameters s M) (hw : Admissible M n w)
    (hl : 1000/s ≤ n*w) (hb : 0 < β) (hp : price Λ s n w < β) :
    ∃ c : Setup, c.Λ = Λ ∧ c.f = frame c.Λ s n w ∧ c.β = β := by
  obtain ⟨r,hr⟩ := near_price hΛ hs hw hl hp
  have hf := frame_scale hΛ hs hw hl
  exact ⟨⟨Λ,_,r,β,hΛ,hb,{hf with duration := le_rfl,steps := le_rfl},
    frame_speed hΛ hs hw,hr.le⟩,rfl,rfl,rfl⟩

theorem frames (hs : Parameters s M) (hp : Comparable s M 2 B p)
    (he : 1000/s ≤ p.n*p.w) (hl : 1000/s ≤ p.n'*p.w') :
    ∃ c d, Frames s B p c d := by
  have hΛ : 0 < p.Λ := lt_of_lt_of_le (by decide) hp.penalty
  have hs' := hs.positive
  have hc := B.factor
  have hb := hp.positive
  obtain ⟨c,hc₁,hc₂,hc₃⟩ := setup_exists (β := (1+s)*p.β) hΛ hs hp.early he
    (by positivity) (hp.first.trans_lt (by nlinarith))
  obtain ⟨d,hd₁,hd₂,hd₃⟩ := setup_exists (β := (B.C+1)*p.β) hΛ hs hp.late hl
    (by positivity) (hp.second.trans_lt (by linarith))
  exact ⟨c,d,hc₁,hc₂,hc₃,hd₁,hd₂,hd₃⟩

def speedRatio (p : PeriodPair) := p.target/p.w

theorem target_bounds (hp : Comparable s M 2 B p) :
    speedRatio p ∈ Icc B.lo B.hi :=
  ⟨(le_div_iff₀ hp.early.positive).mpr hp.lower,
    (div_le_iff₀ hp.early.positive).mpr hp.upper⟩

def threshold (s : ℝ) (B : ComparisonBounds) := B.U*(1+s)/(1-s)

theorem threshold_pos (hs : Parameters s M) (B : ComparisonBounds) : 0 < threshold s B := by
  have := hs.positive
  have : 0 < B.U := lt_of_lt_of_le one_pos B.expansion
  exact div_pos (by positivity) (by linarith [hs.small])

theorem Frames.identities (hf : Frames s B p c d) (hs : Parameters s M)
    (hp : Comparable s M 2 B p) :
    pace c = (1-s)/(1+s)*p.w ∧ tick c/c.β = p.n/p.β := by
  have ht : tick c = p.n*(1+s) := by rw [tick,hf.early,frame_duration c.valid hs hp.early]
  have := hp.early.length
  have := hp.positive
  have := hs.positive
  rw [pace,ht,hf.early,frame_drift c.Λ hs hp.early,hf.earlyβ]
  constructor <;> field_simp

theorem Frames.controls (hf : Frames s B p c d) (hs : Parameters s M)
    (hp : Comparable s M 2 B p) :
    Hull.Bounds c (threshold s B) B.c ∧
      |pace c*speedRatio p| < (c.Λ:ℝ)^10 ∧ penalty c (speedRatio p) ≤ B.D := by
  obtain ⟨ha,ht⟩ := hf.identities hs hp
  have h₁ : 1 < (c.Λ:ℝ)^10 := one_lt_pow₀
    (by rw [hf.earlyΛ]; exact_mod_cast show 1 < p.Λ from hp.penalty) (by decide)
  have hw := hp.early.positive
  have hs' := hs.positive
  have hq : 0 < 1-s := by linarith [hs.small]
  have hU : pace c*threshold s B = B.U*p.w := by rw [ha,threshold]; field_simp
  have hv : pace c*speedRatio p = (1-s)/(1+s)*p.target := by rw [ha,speedRatio]; field_simp
  have hx : 0 < speedRatio p := B.lower.trans_le (target_bounds hp).1
  have hb : pace c ≤ 1 := by
    rw [ha]
    apply le_trans (mul_le_of_le_one_left hw.le ((div_le_one (by positivity)).mpr (by linarith)))
    exact hp.early.upper.trans (by norm_num)
  unfold Hull.Bounds penalty
  rw [abs_of_pos (mul_pos (pace_pos c) (threshold_pos hs B)),hU,
    abs_of_pos (mul_pos (pace_pos c) hx),ht,hf.earlyΛ]
  refine ⟨⟨hp.expanded.trans_lt (hf.earlyΛ ▸ h₁),?_⟩,?_,?_⟩
  · rw [div_mul_eq_mul_div,le_div_iff₀ hp.positive]
    exact hp.deficit
  · rw [hf.earlyΛ] at h₁
    exact ((mul_le_of_le_one_right (pace_pos c).le
      ((target_bounds hp).2.trans B.upper.le)).trans hb).trans_lt h₁
  rw [hv,div_mul_eq_mul_div,div_le_iff₀ hp.positive]
  exact hp.target

theorem Frames.ratios (hf : Frames s B p c d) (hs : Parameters s M)
    (hp : Comparable s M 2 B p) :
    Later.width c d = p.n'*p.w'/(p.n*p.w) ∧
      (c.f.layers:ℝ)/d.f.layers = ((p.n':ℝ)/p.n)⁻¹ := by
  have := hs.positive
  have : 0 < 1-s := by linarith [hs.small]
  have := c.valid
  have : 0 < p.Λ := by rw [← hf.earlyΛ]; exact c.valid
  rw [Later.width,hf.early,hf.late,hf.earlyΛ,hf.lateΛ,frame_drift _ hs hp.early,
    frame_drift _ hs hp.late,frame_layers _ hs hp.early,frame_layers _ hs hp.late,
    inv_div]
  constructor
  · exact mul_div_mul_right _ _ (by linarith [hs.small])
  rw [mul_div_mul_right _ _ (by positivity),mul_div_mul_right _ _ (by positivity)]

theorem Frames.compatible (hf : Frames s B p c d) (hs : Parameters s M)
    (hp : Comparable s M 2 B p) (hw : 1 ≤ p.n'*p.w'/(p.n*p.w)) :
    Later.Compatible c d (B.C+1) := by
  have := B.factor
  have := hs.positive
  have := hp.positive
  have := hp.early.length
  have := hp.early.positive
  have hΛ : 0 < p.Λ := hf.earlyΛ ▸ c.valid
  have ha := (hf.ratios hs hp).1
  refine ⟨hf.lateΛ.trans hf.earlyΛ.symm,by positivity,?_,hw.trans ha.ge,?_⟩
  · rw [div_le_iff₀ c.positive,hf.earlyβ,hf.lateβ]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith
  rw [ha,hf.early,hf.late,hf.earlyΛ,hf.lateΛ,frame_layers _ hs hp.early,
    frame_layers _ hs hp.late]
  calc
    _ = (p.w'/p.w) * (p.n'*(1+s)*(p.Λ:ℝ)^10) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (((div_le_iff₀ hp.early.positive).mpr hp.narrower).trans (by linarith)) (by positivity)

end
end KPZ.Recovery
