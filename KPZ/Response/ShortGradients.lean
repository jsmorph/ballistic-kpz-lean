module

public import KPZ.Response.FlatOscillation

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Fields Calibration

theorem short_seed_tail (s : ℝ≥0) (x : ℤ) (u : ℝ) :
    (clocks s).real {ω | branching 1*s + u < flatLevel x ω} ≤ exp (-u) := by
  let A := branching 1*s + u
  have h := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun _ => (exp_pos _).le)
    (seed_exp_integrable s x zero_le_one) (exp A)
  have ht := (le_div_iff₀' (exp_pos A)).mpr (h.trans (seed_mgf_bound s x zero_le_one))
  rw [← exp_sub,show branching 1*s - A = -u from by unfold A; ring] at ht
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) ht
  intro ω hω
  change exp A ≤ exp (1 * seed x ω)
  rw [exp_le_exp,one_mul]
  exact le_of_lt hω

variable {s : ℝ≥0} {u p δ C : ℝ}

private theorem short_scale (hu : 1 ≤ u) (hδ : 0 < δ) :
    u ≤ u^(max 1 (1/δ)) ∧ u ≤ (u^(max 1 (1/δ)))^δ := by
  have hu₀ := zero_le_one.trans hu
  rw [← rpow_mul hu₀]
  refine ⟨?_,?_⟩
  · simpa using rpow_le_rpow_of_exponent_le hu (le_max_left (1:ℝ) (1/δ))
  · have hh := (div_le_iff₀ hδ).mp (le_max_right (1:ℝ) (1/δ))
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hu hh

private theorem short_bound {T : ℝ≥0} {A : ℝ} (hp : 0 < p)
    (hu : 1 ≤ u) (hT : u ≤ T) (hs : s ≤ T) (hA : branching 1 + 1 ≤ A) (x y : ℤ) :
    (clocks s).real (freeDrop x y (A*T*u^p)) ≤ exp (-u) := by
  have hb : 0 ≤ branching 1 := by unfold branching; positivity
  have ht : (s:ℝ) ≤ T := by exact_mod_cast hs
  have ha : branching 1*s + u ≤ A*T*u^p := by
    apply le_trans _ (le_mul_of_one_le_right (mul_nonneg (by linarith) T.coe_nonneg)
      (one_le_rpow hu hp.le))
    linarith only [hT,mul_le_mul_of_nonneg_left ht hb,mul_le_mul_of_nonneg_right hA T.coe_nonneg]
  refine le_trans (measureReal_mono ?_) (short_seed_tail s x u)
  intro ω hω
  change A*T*u^p < (seed x ω:ℝ) - seed y ω at hω
  exact ha.trans_lt (hω.trans_le (sub_le_self _ (by positivity)))

/-- Uniform in all remaining durations, including durations shorter than
the comparison scale chosen from the tail parameter. -/
theorem short_gradient_tail (ha : AngularContraction) (hc : Fields.CenteredTail) (hg : BetaGrowth)
    (hs : SuperlinearLoss) :
    ∃ A q : ℝ, 1 ≤ A ∧ 0 < q ∧ ∀ᶠ u : ℝ in atTop, ∀ s : ℝ≥0,
      ∀ x y : ℤ, |(y:ℝ)-x| ≤ 2 →
        (clocks s).real (freeDrop x y (A*u^q)) ≤ A*(1+s)*exp (-u) := by
  obtain ⟨C,p,δ,hC,hp,hδ,h⟩ := free_drop_bound ha hc hg hs
  let r := max 1 (1/δ)
  let A := C*beta 1 + C + branching 1 + 1
  have hb := beta_pos 1
  have hc' : 0 < branching 1 := by unfold branching; positivity
  have hA : 1 ≤ A := by unfold A; linarith [mul_pos hC hb]
  have ht : Tendsto (fun u : ℝ => (u^r).toNNReal) atTop atTop :=
    Real.tendsto_toNNReal_atTop.comp (tendsto_rpow_atTop (by unfold r; positivity))
  refine ⟨A,r+p,hA,by unfold r; positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,ht.eventually h,
    (spatialWidth_tendsto hg |>.comp ht).eventually_ge_atTop 2] with u hu h hw s x y hxy
  let T := (u^r).toNNReal
  have hu₀ := zero_lt_one.trans_le hu
  have he : (T:ℝ) = u^r := Real.coe_toNNReal _ (by positivity)
  obtain ⟨hT,hT'⟩ := short_scale hu hδ
  change u ≤ u^r at hT
  change u ≤ (u^r)^δ at hT'
  rw [← he] at hT hT'
  have hT₀ : 1 ≤ T := by exact_mod_cast hu.trans hT
  have hA₀ := zero_lt_one.trans_le hA
  rw [rpow_add hu₀,← he,← mul_assoc]
  rcases le_total s T with hst|hst
  · have hA₁ : branching 1+1 ≤ A := by unfold A; linarith [mul_pos hC hb]
    refine (short_bound hp hu hT hst hA₁ x y).trans ?_
    exact le_mul_of_one_le_left (exp_pos _).le
      (one_le_mul_of_one_le_of_one_le hA (le_add_of_nonneg_right s.coe_nonneg))
  have hb₁ : beta T ≤ T*beta 1 := by simpa using beta_scale_upper zero_lt_one hT₀
  have hA₁ : C*beta 1 ≤ A := by unfold A; linarith
  have hA₂ : C ≤ A := by unfold A; linarith [mul_pos hC hb]
  have hs₁ : C*beta T*u^p ≤ A*T*u^p := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_left hb₁ hC.le,
      mul_le_mul_of_nonneg_right hA₁ T.coe_nonneg]
  have hxy' := hxy.trans (show 2 ≤ spatialWidth T from hw)
  apply le_trans _ ((h _ hu hT' s hst x y (hxy'.trans
    (le_mul_of_one_le_left (spatialWidth_pos (zero_lt_one.trans_le hT₀)).le hu))).trans ?_)
  · exact measureReal_mono (fun _ hω => hs₁.trans_lt hω)
  · gcongr
    linarith

end Response

end
end KPZ
