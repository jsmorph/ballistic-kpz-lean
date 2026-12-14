module

public import KPZ.Response.FreeDifference
public import KPZ.Response.WindowSup

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Calibration Fields
open scoped ENNReal

def flatLevel (i : ℤ) (ω : Slice) : ℝ := seed i ω

def flatIncrement (i : ℤ) (ω : Slice) : ℝ := flatLevel i ω - flatLevel 0 ω

@[fun_prop] theorem measurable_flatLevel (i : ℤ) : Measurable (flatLevel i) := by
  unfold flatLevel
  fun_prop

@[fun_prop] theorem measurable_flatIncrement (i : ℤ) : Measurable (flatIncrement i) :=
  (measurable_flatLevel i).sub (measurable_flatLevel _)

theorem flatLevel_norm :
    ∃ B : ℝ, 0 < B ∧ ∀ N : ℝ≥0, 1 ≤ N → ∀ i : ℤ,
      NormBound (clocks N) (flatLevel i) 8 (B*N) := by
  have hB : 0 < branching 1 := by unfold branching; positivity
  have hf : 0 < (Nat.factorial 10:ℝ) := by positivity
  have hs := shellSum_pos
  let D := ((1+2^8*(Nat.factorial 10:ℝ)*shellSum)^((8:ℝ≥0∞).toReal)⁻¹)
  refine ⟨D*(branching 1+1),by unfold D; positivity,?_⟩
  intro N hN i
  have hN₁ : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hN₀ := zero_lt_one.trans_le hN₁
  rw [mul_assoc]
  apply norm_of_tail (m := 8) (r := 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by positivity) hf (measurable_flatLevel i)
  intro u hu
  have hu₀ := zero_lt_one.trans_le hu
  let A := branching 1*N + u
  have h := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun _ => (exp_pos _).le)
    (seed_exp_integrable N i zero_le_one) (exp A)
  have ht := (le_div_iff₀' (exp_pos A)).mpr (h.trans (seed_mgf_bound N i zero_le_one))
  rw [← exp_sub,show branching 1*N - A = -u from by unfold A; ring,exp_neg] at ht
  apply le_trans _ (ht.trans ?_)
  · apply measureReal_mono _ (measure_ne_top _ _)
    intro ω hω
    change exp A ≤ exp (1 * seed i ω)
    change u^(1:ℝ) * ((branching 1+1)*N) < |(seed i ω:ℝ)| at hω
    rw [rpow_one,abs_of_nonneg (by positivity)] at hω
    rw [exp_le_exp,one_mul]
    unfold A
    linarith only [hω,le_mul_of_one_le_left (mul_pos hB hN₀).le hu,
      le_mul_of_one_le_right hu₀.le hN₁]
  · rw [← one_div,div_le_div_iff₀ (exp_pos _) (by positivity),one_mul,mul_comm]
    exact (div_le_iff₀ hf).mp (pow_div_factorial_le_exp u hu₀.le 10)

private theorem rare_event {b : ℝ} (hb : 0 < b) (C : ℝ) :
    ∀ᶠ n : ℝ in atTop, 6*C*n^4*exp (-(n^b)) ≤ ((n^4)⁻¹)^8 := by
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (36/b) 1 (by norm_num)).comp
    (tendsto_rpow_atTop hb)).const_mul (6*C)
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one),eventually_gt_atTop 0] with n hn hn₀
  change 6*C*((n^b)^(36/b) * exp (-1*n^b)) < 1 at hn
  rw [← rpow_mul hn₀.le,mul_div_cancel₀ _ hb.ne',neg_one_mul,
    show (36:ℝ) = ↑(36:ℕ) by norm_num,rpow_natCast] at hn
  rw [inv_pow,← one_div,le_div_iff₀ (by positivity)]
  exact le_trans (le_of_eq (by ring)) hn.le

theorem flatIncrement_tail {n N : ℝ≥0} {C p u : ℝ}
    (hn : 1 ≤ n) (hN : N ≤ n^2) (hC : 0 < C)
    (h : ∀ x y : ℤ, |(y:ℝ)-x| ≤ u * spatialWidth n →
      (clocks N).real (freeDrop x y (C*beta n*u^p)) ≤ C*N*exp (-u))
    {R : ℕ} (hR : (R:ℝ) ≤ u * spatialWidth n) (hR' : (R:ℝ) ≤ (n:ℝ)^2) :
    (clocks N).real {ω | C*beta n*u^p < |windowSup flatIncrement R ω|} ≤
      6*C*(n:ℝ)^4*exp (-u) := by
  simp only [abs_of_nonneg (windowSup_nonneg _ _ _)]
  have hn₀ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : ((window 0 R).card:ℝ) ≤ 3*(n:ℝ)^2 := by
    rw [window_card]
    push_cast
    linarith only [hR',one_le_pow₀ hn₀ (n := 2)]
  apply le_trans (windowSup_measure (B := C*N*exp (-u) + C*N*exp (-u)) R ?_)
  · apply le_trans (mul_le_mul h₁ _ (by positivity) (by positivity))
    · exact le_of_eq (show 3*(n:ℝ)^2 * (2*C*(n:ℝ)^2*exp (-u)) =
        6*C*(n:ℝ)^4*exp (-u) by ring)
    · linarith only [mul_le_mul_of_nonneg_left (show (N:ℝ) ≤ (n:ℝ)^2 by exact_mod_cast hN)
        (show 0 ≤ C*exp (-u) by positivity)]
  · intro i hi
    have hi' : |(i:ℝ)| ≤ u * spatialWidth n := by
      rw [mem_window,sub_zero] at hi
      rw [← cast_abs_int]
      exact (Nat.cast_le.mpr hi).trans hR
    apply le_trans _ ((measureReal_union_le _ _).trans (add_le_add
      (h i 0 (by simpa using hi')) (h 0 i (by simpa using hi'))))
    apply measureReal_mono _ (measure_ne_top _ _)
    intro ω hω
    change C*beta n*u^p < |flatIncrement i ω| at hω
    rcases lt_abs.mp hω with h'|h'
    · exact .inl h'
    · exact .inr (by simpa [flatIncrement,flatLevel,freeDrop] using h')

def FlatOscillation : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ b C : ℝ, 0 < b ∧ 0 < C ∧
    ∀ᶠ n : ℝ≥0 in atTop, ∀ N : ℝ≥0, n ≤ N → N ≤ n^2 → ∀ R : ℕ,
      (R:ℝ) ≤ (n:ℝ)^b * spatialWidth n →
        NormBound (clocks N) (windowSup flatIncrement R) 4 (C*beta n*(n:ℝ)^ε)

/-- The full-window fourth moment used in (plb-transfer) and (sq-mixed). -/
theorem flat_oscillation (ha : AngularContraction) (hc : Fields.CenteredTail) (hg : BetaGrowth)
    (hs : SuperlinearLoss) : FlatOscillation := by
  obtain ⟨C,p,δ,hC,hp,hδ,h⟩ := free_drop_bound ha hc hg hs
  obtain ⟨B,hB,h₀⟩ := flatLevel_norm
  intro ε hε
  let b := min 1 (min δ (ε/p))
  have hb : 0 < b := by unfold b; positivity
  have hb₁ : b ≤ 1 := min_le_left _ _
  have hb₂ : b ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hb₃ : b*p ≤ ε :=
    (le_div_iff₀ hp).mp ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨b,C+6*B,hb,by positivity,?_⟩
  have ht := NNReal.tendsto_coe_atTop.mpr tendsto_id
  filter_upwards [eventually_ge_atTop 1,h,ht.eventually (rare_event hb C)]
    with n hn h hr N hnN hN R hR
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans_le hn₁
  have hu := one_le_rpow hn₁ hb.le
  have ht := h _ hu (rpow_le_rpow_of_exponent_le hn₁ hb₂) _ hnN
  have hw : (R:ℝ) ≤ (n:ℝ)^2 := by
    apply hR.trans
    rw [sq]
    exact mul_le_mul (by simpa using rpow_le_rpow_of_exponent_le hn₁ hb₁)
      (spatialWidth_le n) (spatialWidth_pos (zero_lt_one.trans_le hn)).le hn₀.le
  have hh := (flatIncrement_tail hn hN hC ht hR hw).trans hr
  have h₁ (i : ℤ) := h₀ N (hn.trans hnN) i
  have h₂ := windowSup_norm (by norm_num : (1:ℝ≥0∞) ≤ 8) measurable_flatIncrement
    (fun i => (h₁ i).sub (h₁ 0) (by norm_num)) R
  have hv := beta_pos n
  apply (h₂.on_small_event (measurable_windowSup measurable_flatIncrement _)
    (by positivity) (by positivity) hh).mono
  have hcard : ((window 0 R).card:ℝ) ≤ 3*(n:ℝ)^2 := by
    rw [window_card]
    push_cast
    linarith only [hw,one_le_pow₀ hn₁ (n := 2)]
  have hN' : (N:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast hN
  have h₃ : ((n:ℝ)^4)⁻¹ * ((window 0 R).card * (B*N + B*N)) ≤ 6*B :=
    calc
      _ ≤ ((n:ℝ)^4)⁻¹ * (3*(n:ℝ)^2 * (B*(n:ℝ)^2 + B*(n:ℝ)^2)) := by gcongr
      _ = _ := by field_simp; ring
  rw [← rpow_mul hn₀.le,add_mul,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hn₁ hb₃)
    (by positivity)) (h₃.trans ((le_mul_of_one_le_right (by positivity)
      (beta_one_le n)).trans (le_mul_of_one_le_right (by positivity) (one_le_rpow hn₁ hε.le))))

end Response

end
end KPZ
