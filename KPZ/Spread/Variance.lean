module

public import KPZ.Spread.Concentration
public import KPZ.OnePoint

@[expose] public section

namespace KPZ.Spread

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

variable {κ C : ℝ} {t : ℝ≥0}

theorem variance_tail (t : ℝ≥0) {r : ℝ} (hr : 0 ≤ r) :
    r^2 * (clocks t).real {ω | r ≤ |(height 0 ω:ℝ) - mean t|} ≤ heightVariance t := by
  have hm : Measurable (fun ω => (height 0 ω:ℝ)) := by fun_prop
  have hl : MemLp (fun ω => (height 0 ω:ℝ)) 2 (clocks t) :=
    (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr (height_pow_integrable t 0 2)
  have h₂ : Integrable (fun ω => ((height 0 ω:ℝ) - mean t)^2) (clocks t) :=
    (hl.sub (memLp_const (mean t))).integrable_sq
  rw [heightVariance,variance_eq_integral hm.aemeasurable,mean_height]
  apply le_trans _ (mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun _ => sq_nonneg _) h₂ (r^2))
  refine mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg r)
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  nlinarith [sq_abs ((height 0 ω:ℝ) - mean t)]

theorem no_ring (t : ℝ≥0) :
    exp (-(t:ℝ)) ≤ (clocks t).real {ω | height 0 ω = 0} := by
  rw [dual_event t (fun n => n = 0)]
  have h₀ : (clocks t).real {ω | best (ω {0}) 0 = 0} = exp (-(t:ℝ)) := by
    have hm := (single_clock 0 t).measureReal_preimage (measurableSet_singleton 0).nullMeasurableSet
    exact hm.trans (by simp [poissonMeasure_real_singleton])
  rw [← h₀]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [clocks_consistent t,finite_depth t] with ω hc hd
  intro h
  change best (ω {0}) 0 = 0 at h
  obtain ⟨B,w,hp,he⟩ := (hd 0).attained
  rw [← he]
  by_contra hn
  have hi : ∀ {r x w}, Path r x w → score w ≠ 0 → x ∈ r := by
    intro r x w p
    induction p with
    | nil => simp [score]
    | skip _ _ ih => exact fun h => List.mem_cons_of_mem _ (ih h)
    | act => exact fun _ => List.mem_cons_self
  have hr : (1:ℝ) ≤ (best (ω {0}) 0 : ℝ) := rings_of_mem hc (hi hp hn)
  norm_num [h] at hr

theorem variance_compact (ht : 2 ≤ (t:ℝ)) : exp (-(t:ℝ)) ≤ heightVariance t := by
  have hh := variance_tail t zero_le_one
  rw [one_pow,one_mul] at hh
  apply (no_ring t).trans
  apply le_trans _ hh
  refine measureReal_mono ?_
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [hω,Nat.cast_zero,zero_sub,abs_neg]
  exact le_trans (by linarith [mean_lower t] : 1 ≤ mean t) (le_abs_self _)

theorem Concentration.variance_large (h : Concentration κ C) (hk : 0 < κ) (hc : 0 < C) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ t : ℝ≥0 in atTop, a*(t:ℝ)^κ ≤ heightVariance t := by
  let d := 1/(8*C)
  have hd : 0 < d := by unfold d; positivity
  refine ⟨d^2/2,by positivity,?_⟩
  have hu := (tendsto_rpow_atTop (half_pos hk)).comp
    (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  filter_upwards [hu.eventually_ge_atTop (4*C),eventually_ge_atTop 2] with t ht he
  have he' : 2 ≤ (t:ℝ) := by exact_mod_cast he
  have hp : (0:ℝ) < t := by linarith
  let r := d*(t:ℝ)^(κ/2)
  have hr : 0 < r := by unfold r; positivity
  let A := {ω | r ≤ |(height 0 ω:ℝ)-mean t|}
  have hb : (clocks t).real Aᶜ ≤ 1/2 := by
    apply le_trans _ ((h t he' (mean t-r) (2*r) (by positivity)).trans ?_)
    · refine measureReal_mono ?_
      intro ω hω
      have hx : |(height 0 ω:ℝ)-mean t| < r := not_le.mp hω
      rw [abs_lt] at hx
      constructor <;> linarith
    rw [neg_div,rpow_neg hp.le,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    have ht' : 4*C ≤ (t:ℝ)^(κ/2) := ht
    have hd' : C*d = 1/8 := by unfold d; field_simp
    unfold r
    linarith only [ht',congrArg (fun y => y*(t:ℝ)^(κ/2)) hd']
  have hn : 1/2 ≤ (clocks t).real A := by
    have hm : MeasurableSet A := measurableSet_le measurable_const (by fun_prop)
    rw [probReal_compl_eq_one_sub hm] at hb
    linarith
  apply le_trans _ (variance_tail t hr.le)
  apply le_trans _ (mul_le_mul_of_nonneg_left hn (sq_nonneg r))
  unfold r
  rw [mul_pow,← rpow_mul_natCast hp.le,Nat.cast_ofNat,div_mul_cancel₀ _ (by norm_num)]
  exact le_of_eq (by ring)

theorem Concentration.variance (h : Concentration κ C) (hk : 0 < κ) (hc : 0 < C) :
    ∃ a : ℝ, 0 < a ∧ ∀ t : ℝ≥0, 2 ≤ (t:ℝ) → a*(t:ℝ)^κ ≤ heightVariance t := by
  obtain ⟨b,hb,hh⟩ := h.variance_large hk hc
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hh.and (eventually_gt_atTop 0))
  have hp := NNReal.coe_pos.mpr (hT T le_rfl).2
  refine ⟨min b (exp (-(T:ℝ))/(T:ℝ)^κ),by positivity,fun t h₂ => ?_⟩
  rcases le_total T t with h₁|h₁
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans (hT t h₁).1
  apply le_trans _ (variance_compact h₂)
  have hu : (t:ℝ) ≤ T := h₁
  apply le_trans _ (exp_monotone (neg_le_neg hu))
  apply le_trans (mul_le_mul (min_le_right _ _) (rpow_le_rpow t.coe_nonneg hu hk.le)
    (by positivity) (by positivity))
  exact (div_mul_cancel₀ _ (by positivity)).le

end
end KPZ.Spread
