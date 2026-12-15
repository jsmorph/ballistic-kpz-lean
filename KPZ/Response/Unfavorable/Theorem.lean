module

public import KPZ.Response.Unfavorable.Events
public import KPZ.Gain.Theorem
public import KPZ.Centered.Theorem

@[expose] public section

namespace KPZ.Response

open MeasureTheory Filter Set Topology Real Calibration Fields Unfavorable
open scoped NNReal
noncomputable section

variable {A H K D W b : ℝ} {r R : ℕ} {z : ℤ} {t : ℝ≥0}

private theorem round_band (hA : 0 < A) (hK : 0 < K) (hW : 1 ≤ W) (b : ℝ) :
    ∃ (z : ℤ) (r R : ℕ), (r:ℝ) ≤ (A+2)*W ∧ K*W ≤ R ∧
      band b (A*W) ⊆ window z r ∧ window z R ⊆ band b ((A+K+2)*W) := by
  have hw := zero_lt_one.trans_le hW
  have hb : |b-⌊b⌋| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le b))]
    linarith only [Int.lt_floor_add_one b]
  refine ⟨⌊b⌋,⌈A*W+1⌉₊,⌈K*W⌉₊,?_,Nat.le_ceil _,?_,?_⟩
  · refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ A*W+1)).le.trans ?_
    linarith only [hW]
  · intro x hx
    rw [mem_window,← Nat.cast_le (α := ℝ),cast_abs_int,Int.cast_sub]
    exact ((abs_sub_le (x:ℝ) b ⌊b⌋).trans (add_le_add (mem_band.mp hx) hb)).trans (Nat.le_ceil _)
  · intro x hx
    rw [mem_window,← Nat.cast_le (α := ℝ),cast_abs_int,Int.cast_sub] at hx
    have hr := hx.trans (Nat.ceil_lt_add_one (by positivity : 0 ≤ K*W)).le
    rw [abs_sub_comm] at hb
    rw [mem_band]
    apply (abs_sub_le (x:ℝ) ⌊b⌋ b).trans
    linarith only [hr,hb,hW,mul_nonneg hA.le hw.le]

private theorem favorable_prob (hi : band b (A*spatialWidth t) ⊆ window z r)
    (ho : window z R ⊆ band b (D*spatialWidth t)) :
    (historyLaw (window z R) t).real (Ramp.forcing z r (speed*t + H*beta t)) ≤
      (clocks t).real (favorable (A*spatialWidth t) (H*beta t) (D*spatialWidth t) b t) := by
  rw [← (clocks_in t _).measureReal_preimage MeasurableSet.of_discrete.nullMeasurableSet]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [clocks_consistent t] with ω hc
  intro h
  apply favorable_up (ω := fun _ => ω (window z R)) (hc.sublist ho)
  intro x hx y hy
  obtain ⟨w,hw,he,hs⟩ := h x (hi hx) y (hi hy)
  exact ⟨w,hw,he,by linarith only [hs]⟩

/-- Lemma 19.7.  Both probability bounds hold uniformly in the real center.
The path descriptions are `favorable_iff` and `unfavorable_iff`. -/
theorem lemma_19_7 (hA : 0 < A) (hH : 0 < H) :
    ∃ D δ : ℝ, A < D ∧ 0 < δ ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ b : ℝ,
      δ ≤ (clocks t).real (favorable (A*spatialWidth t) (H*beta t) (D*spatialWidth t) b t) ∧
      δ ≤ (clocks t).real (unfavorable (A*spatialWidth t) (H*beta t) b t) := by
  have hk : LocalKernel 0.99 := local_of_growth angular_contraction Centered.tail beta_growth
    (by norm_num)
  have hd : 0 < A+2 := by positivity
  obtain ⟨p,K,hp,hK,hg⟩ := Force.local_gain angular_contraction beta_growth hk hd hH
  obtain ⟨q,hq,hl⟩ := local_loss angular_contraction beta_growth beta_upper_growth hk hd hH
  refine ⟨A+K+2,min p q,by linarith,lt_min hp hq,?_⟩
  filter_upwards [hg,hl,(spatialWidth_tendsto beta_growth).eventually_ge_atTop 1] with
    t hg hl hw b
  obtain ⟨z,r,R,hr,hR,hi,ho⟩ := round_band hA hK hw b
  refine ⟨((min_le_left p q).trans (hg r R hr hR z)).trans (favorable_prob hi ho),
    ((min_le_right p q).trans (hl r hr z)).trans (measureReal_mono ?_)⟩
  exact fun _ h B x hx => h B x (hi hx)

end
end KPZ.Response
