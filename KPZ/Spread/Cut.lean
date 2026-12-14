module

public import KPZ.Spread.Exit
public import KPZ.Calibration.Width

@[expose] public section

namespace KPZ.Spread

open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal
noncomputable section

variable {x : ℤ} {k l : ℕ} {s t : ℝ≥0} {h : ℝ}

theorem extend_vertical {x k u T : ℝ} (hk : 0 ≤ k) (ht : 0 < T)
    (hu : u ≤ T) (hf : shape x k ≤ u) :
    T * loss (x/T) ≤ speed*u - k := by
  have hv := speed_pos
  have hz := (scoreShape_spec (x := 0) (t := 1) (by norm_num) (by norm_num)).2.2
  rw [scoreShape_zero,mul_one] at hz
  have hr := sub_nonneg.mpr hu
  have he := shape_smul 0 hv.le hr
  rw [mul_zero,hz,mul_one] at he
  have hi := shape_subadd x 0 hk (mul_nonneg hr hv.le)
  rw [add_zero,he] at hi
  have hy : shape (x/T) ((k+(T-u)*speed)/T) ≤ 1 := by
    apply le_of_mul_le_mul_left _ ht
    rw [← shape_smul _ (by positivity) ht.le,mul_div_cancel₀ _ ht.ne',
      mul_div_cancel₀ _ ht.ne',mul_one]
    linarith
  have hh := (div_le_iff₀ ht).mp (le_profile (by positivity) hy)
  unfold loss
  linarith

def CutGap (t : ℝ≥0) (h : ℝ) (x : ℤ) : Prop :=
  (speed+3)*h ≤ 2*t * loss (x/(2*(t:ℝ)))

theorem CutGap.prefix (hg : CutGap t h x) (hh : 0 < h) (hu : h ≤ t)
    (hs : s ≤ t) (hk : speed*s ≤ k+2*h) :
    (s:ℝ)+h ≤ mu x k := by
  have hp := hh.trans_le hu
  have hs' : (s:ℝ) ≤ t := hs
  by_contra! hn
  have he := extend_vertical (Nat.cast_nonneg k) (by positivity : (0:ℝ) < 2*t)
    (by linarith : (s:ℝ)+h ≤ 2*t) ((shape_le_mu x k).trans hn.le)
  unfold CutGap at hg
  linarith

theorem through_probability (s t : ℝ≥0) (x : ℤ) (k l : ℕ) :
    (clocks (s+t)).real (through x k l) ≤
      arrival x k s + (clocks t).real {ω | l ≤ seed 0 ω} := by
  let μ := (clocks s).prod (clocks t)
  let U := {ω | (point x k).arrived ω}
  let V := {ω | l ≤ seed x ω}
  have hm : MeasurableSet V :=
    measurableSet_le measurable_const (measurable_seed x)
  have hf : μ.real (Prod.fst ⁻¹' U) = arrival x k s :=
    measurePreserving_fst.measureReal_preimage (point x k).measurable_arrived.nullMeasurableSet
  have hg : μ.real (Prod.snd ⁻¹' V) = (clocks t).real {ω | l ≤ seed 0 ω} := by
    rw [measurePreserving_snd.measureReal_preimage hm.nullMeasurableSet]
    have hl : MeasurableSet {m : ℕ | l ≤ m} := .of_discrete
    exact congrArg ENNReal.toReal ((Measure.map_apply (measurable_seed x) hl).symm.trans
      ((congrArg (fun m : Measure ℕ => m {a | l ≤ a}) (seed_stationary t x)).trans
        (Measure.map_apply (measurable_seed 0) hl)))
  rw [← (join_clocks s t).measureReal_preimage (measurable_through x k l).nullMeasurableSet,
    ← hf,← hg]
  apply le_trans _ (measureReal_union_le _ _)
  apply ENNReal.toReal_mono (measure_ne_top μ _)
  apply measure_mono_ae
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (finite_depth t)] with p hp
  exact fun h => through_cut h (hp _)

def cutError (t : ℝ≥0) (h : ℝ) := exp (-(h^2)/(16*speed^2*t))

theorem cut_error_le {d : ℝ} (hd : 0 < d) (hu : d ≤ 16*speed^2*t) :
    exp (-(h^2)/d) ≤ cutError t h := by
  unfold cutError
  rw [neg_div,neg_div,exp_le_exp,neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (sq_nonneg _) hd hu

theorem CutGap.prefix_probability (hg : CutGap t h x) (hh : 0 < h) (hu : h ≤ t)
    (hs : s ≤ t) (hk : speed*s ≤ k+2*h) :
    arrival x k s ≤ cutError t h := by
  apply (point_early s x k hh (hg.prefix hh hu hs hk)).trans
  have hs' : (s:ℝ) ≤ t := hs
  apply cut_error_le (by positivity)
  linarith [mul_le_mul_of_nonneg_right (one_le_pow₀ speed_lower (n := 2)) t.coe_nonneg]

theorem suffix_probability (hh : 0 < h) (hu : h ≤ t) (hs : s ≤ t)
    (hl : speed*s + h ≤ l) :
    (clocks s).real {ω | l ≤ seed 0 ω} ≤ cutError t h := by
  have hv := speed_pos
  have hs' : (s:ℝ) ≤ t := hs
  apply le_trans _ (cut_error_le (by positivity : (0:ℝ) < 8*speed^2*(s+h))
    (by linarith [mul_le_mul_of_nonneg_left (add_le_add hs' hu) (sq_nonneg speed)]))
  have hu' := ENNReal.toReal_mono ENNReal.ofReal_ne_top (free_upper s hh.le)
  rw [ENNReal.toReal_ofReal (exp_pos _).le] at hu'
  apply le_trans _ hu'
  exact measureReal_mono (fun _ he => hl.trans (Nat.cast_le.mpr he))

theorem CutGap.through (hg : CutGap t h x) (hh : 0 < h) (hu : h ≤ t)
    (hk : speed*t-h ≤ (k:ℝ)+l) :
    (clocks t).real (Spread.through x k l) ≤ 2 * cutError t h := by
  have hv := speed_pos
  by_cases he : speed*t ≤ k+2*h
  · have h₁ := hg.prefix_probability hh hu le_rfl he
    apply le_trans _ (h₁.trans (le_mul_of_one_le_left (exp_pos _).le (by norm_num : (1:ℝ) ≤ 2)))
    exact measureReal_mono fun _ h => through_prefix h
  let s : ℝ≥0 := ⟨(k+2*h)/speed,by positivity⟩
  have heq : speed * s = k+2*h := mul_div_cancel₀ _ hv.ne'
  have hs : s ≤ t := by
    change ((k:ℝ)+2*h)/speed ≤ (t:ℝ)
    rw [div_le_iff₀ hv,mul_comm (t:ℝ)]
    exact (not_le.mp he).le
  have hl : speed*(↑(t-s):ℝ) + h ≤ l := by
    rw [NNReal.coe_sub hs]
    linarith
  have ht := through_probability s (t-s) x k l
  rw [add_tsub_cancel_of_le hs] at ht
  rw [two_mul]
  exact ht.trans (add_le_add (hg.prefix_probability hh hu hs heq.le)
    (suffix_probability hh hu tsub_le_self hl))

end
end KPZ.Spread
