module

public import KPZ.Centered.Integer

@[expose] public section

namespace KPZ.Centered

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields PressureBlocks Barrier Real

variable {s t : ℝ≥0} {a b : ℝ}

theorem upper_wait (hst : s ≤ t) (x : ℤ) (he : a + speed*((t:ℝ)-s) ≤ b) :
    (clocks t).real {ω | b < Q0 t 0 x ω} ≤
      (clocks s).real {ω | a < Q0 s 0 x ω} := by
  obtain ⟨r,rfl⟩ := exists_add_of_le hst
  have hj := join_clocks s r
  have h₁ : MeasurableSet {ω | b < Q0 (s+r) 0 x ω} :=
    measurableSet_lt measurable_const (measurable_Q0 _ _ _)
  have h₂ : MeasurableSet {ω | a < Q0 s 0 x ω} :=
    measurableSet_lt measurable_const (measurable_Q0 _ _ _)
  rw [← hj.measureReal_preimage h₁.nullMeasurableSet,
    ← (measurePreserving_fst (ν := clocks r)).measureReal_preimage h₂.nullMeasurableSet]
  apply real_mono_ae
  filter_upwards [hj.quasiMeasurePreserving.ae (finite_depth _)] with p hp hω
  change b < Q0 (s+r) 0 x (join p) at hω
  change a < Q0 s 0 x p.1
  unfold Q0 at *
  linarith only [hω,he,score0_wait 0 x p.1 p.2 (hp 0)]

theorem seed_lower (ht : 0 < t) (x : ℤ) (u : ℝ) :
    (clocks t).real {ω | Q0 t 0 x ω < -((1+u)*beta t)} ≤ exp (-u) := by
  let Z (ω : Slice) := exp (1/beta t * ((seed 0 ω : ℝ) - speed*t))
  have hb := beta_pos t
  have hi : Integrable Z (clocks t) := seed_centered_integrable (one_div_pos.mpr hb).le _
  have h₀ : 0 ≤ᵐ[clocks t] Z := ae_of_all _ fun _ => (exp_pos _).le
  have hm := mul_meas_ge_le_integral_of_nonneg h₀ hi (exp (1+u))
  apply le_trans _ (show (clocks t).real {ω | exp (1+u) ≤ Z ω} ≤ _ from ?_)
  · apply real_mono_ae
    filter_upwards [finite_depth t] with ω hd h
    change Q0 t 0 x ω < _ at h
    unfold Q0 at h
    apply exp_monotone
    rw [one_div,← div_eq_inv_mul,le_div_iff₀ hb]
    linarith only [h,score0_le_seed (hd 0) x]
  apply le_of_mul_le_mul_left _ (exp_pos (1+u))
  rw [← exp_add,add_neg_cancel_right]
  exact hm.trans (seed_cost_mgf ht)

namespace Regime

variable (R : Regime)

theorem upper_error :
    ∃ C : ℝ, 10 ≤ C ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ u : ℝ, 1 ≤ u → ∀ x : ℤ, |(x:ℝ)| ≤ t/2 →
      (clocks t).real {ω | C*u*(B t x+beta t) < Q0 t 0 x ω} ≤
        exp (-u) + 3*exp (-((t:ℝ)^(R.α/128))) := by
  obtain ⟨C,hC,h⟩ := R.integer_upper
  obtain ⟨D,hD,hd⟩ := R.compare_mean
  have hc := zero_lt_one.trans_le hC
  have hd' := zero_lt_one.trans_le hD
  let L := C*(D+1)+10
  have hL : 10 ≤ L := le_add_of_nonneg_left (by positivity)
  refine ⟨L,hL,?_⟩
  have ht₀ := NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hn₀ : Tendsto (fun t : ℝ≥0 => ⌊(t:ℝ)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp ht₀
  filter_upwards [hn₀.eventually h,hn₀.eventually ((tendsto_natCast_atTop_atTop (R := ℝ≥0)).eventually hd),
    hn₀.eventually_ge_atTop 2] with t h hd hn u hu x hx
  let n := ⌊(t:ℝ)⌋₊
  have hn₂ : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn' : (n:ℝ≥0) ≤ t := by exact_mod_cast Nat.floor_le t.coe_nonneg
  have ht' : (t:ℝ) < n+1 := Nat.lt_floor_add_one _
  have ht : (t:ℝ) ≤ 2*↑(n:ℝ≥0) := by rw [NNReal.coe_natCast];linarith
  have he : (t:ℝ)^(R.α/128) ≤ (n:ℝ)^(R.α/64) := by
    have := R.A.alpha
    rw [show R.α/64 = (2:ℕ)*(R.α/128) by push_cast;ring,rpow_natCast_mul (by positivity)]
    exact rpow_le_rpow t.coe_nonneg (by nlinarith) (by positivity)
  have he := he.trans (rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ (n:ℝ))
    (show R.α/64 ≤ R.α*0.235 by linarith [R.A.alpha]))
  apply le_trans _ ((h u hu x).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (exp_monotone (neg_le_neg he)) (by norm_num))))
  apply upper_wait hn'
  let F := B t x+beta t
  have hb : 1 ≤ F := (beta_one_le _).trans (le_add_of_nonneg_left (B_nonneg _ _))
  have h₁ := hd t hn' ht x hx
  have h₂ : beta n ≤ F := (beta_mono (by exact_mod_cast (show 0 < (n:ℝ) by linarith)) hn').trans
    (le_add_of_nonneg_left (B_nonneg _ _))
  have h₃ : B n x + beta n ≤ (D+1)*F := by
    rw [add_mul,one_mul]
    exact add_le_add h₁ h₂
  have hu₀ := zero_lt_one.trans_le hu
  have h₄ : speed*((t:ℝ)-↑(n:ℝ≥0)) ≤ 10*u*F := by
    rw [NNReal.coe_natCast]
    exact (mul_le_of_le_one_right speed_pos.le (by linarith)).trans
      ((speed_ten.trans (le_mul_of_one_le_right (by norm_num) hu)).trans
        (le_mul_of_one_le_right (by positivity) hb))
  change C*u*(B n x+beta n)+speed*((t:ℝ)-↑(n:ℝ≥0)) ≤ L*u*F
  unfold L
  linarith only [h₄,mul_le_mul_of_nonneg_left h₃ (show 0 ≤ C*u by positivity)]

include R in
theorem absolute :
    ∃ C p : ℝ, 10 ≤ C ∧ 1 ≤ p ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ u : ℝ, 1 ≤ u →
      ∀ x : ℤ, |(x:ℝ)| ≤ t/2 →
      (clocks t).real {ω | C*u^p*(B t x+beta t) < |Q0 t 0 x ω|} ≤ 5*exp (-u) := by
  obtain ⟨C,hC,h⟩ := R.upper_error
  let δ := R.α/128
  have hδ : 0 < δ := div_pos R.A.alpha (by norm_num)
  let p := max 1 δ⁻¹
  have hp : 1 ≤ p := le_max_left _ _
  have hc : 0 < C := by linarith
  refine ⟨C,p,hC,hp,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with t h ht u hu x hx
  let F := B t x+beta t
  have hb : 1 ≤ F := (beta_one_le _).trans (le_add_of_nonneg_left (B_nonneg _ _))
  have hu₀ := zero_lt_one.trans_le hu
  have h₀ : u ≤ u^p := by simpa using rpow_le_rpow_of_exponent_le hu hp
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₀ hc.le)
    (zero_le_one.trans hb)
  have h₂ : (1+u)*beta t ≤ C*u^p*F := by
    apply le_trans _ h₁
    exact mul_le_mul (by nlinarith) (le_add_of_nonneg_left (B_nonneg _ _)) (beta_pos _).le
      (mul_nonneg hc.le hu₀.le)
  have h₃ : (clocks t).real {ω | C*u^p*F < Q0 t 0 x ω} ≤ 4*exp (-u) := by
    rcases le_or_gt u ((t:ℝ)^δ) with he|he
    · refine (measureReal_mono (fun _ hx => h₁.trans_lt hx)).trans ((h u hu x hx).trans ?_)
      linarith only [exp_monotone (neg_le_neg he)]
    have hp' : (t:ℝ) ≤ u^p := by
      calc
        _ = ((t:ℝ)^δ)^δ⁻¹ := (rpow_rpow_inv t.coe_nonneg hδ.ne').symm
        _ ≤ u^δ⁻¹ := rpow_le_rpow (by positivity) he.le (by positivity)
        _ ≤ _ := rpow_le_rpow_of_exponent_le hu (le_max_right _ _)
    have h₄ : speed*t ≤ C*u^p*F :=
      (mul_le_mul (speed_ten.trans hC) hp' t.coe_nonneg hc.le).trans
        (le_mul_of_one_le_right (by positivity) hb)
    have hz : {ω | C*u^p*F < Q0 t 0 x ω} = ∅ :=
      Set.eq_empty_of_forall_notMem (fun ω hω => (show C*u^p*F < Q0 t 0 x ω from hω).not_ge
        ((sub_le_self _ (score0_nonneg 0 x ω)).trans h₄))
    rw [hz,measureReal_empty]
    positivity
  apply le_trans _ ((measureReal_union_le _ _).trans
    ((add_le_add h₃ (seed_lower (zero_lt_one.trans_le ht) x u)).trans (by linarith)))
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hω
  change C*u^p*F < |Q0 t 0 x ω| at hω
  rcases lt_abs.mp hω with hu|hu
  · exact Or.inl hu
  right
  change Q0 t 0 x ω < -((1+u)*beta t)
  linarith only [hu,h₂]

end Regime

end
end KPZ.Centered
