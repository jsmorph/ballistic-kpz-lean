module

public import KPZ.MeshLift
public import KPZ.MeshUpper
public import KPZ.Penalty.Rational

@[expose] public section

namespace KPZ.Penalty

open MeasureTheory Filter Topology Real
noncomputable section

variable {Λ n : ℕ} {x : ℤ} {d C q : ℝ}

theorem mean_from_failure {b : ℝ} (hx : |(x:ℝ)| ≤ Λ) (hd : d ≤ speed*Λ)
    (hf : (law Λ n).real {z | gain Λ z 0 x < d} ≤ b) :
    d ≤ mean Λ n x + b * (speed*Λ + Λ^2) := by
  let E := {z : Block n | gain Λ z 0 x < d}
  let H := speed*Λ + Λ^2
  have hH : 0 ≤ H := by have := speed_pos; unfold H; positivity
  have hm : MeasurableSet E := measurableSet_lt (measurable_gain _ _ _ _) measurable_const
  have hi : Integrable (E.indicator fun _ => H) (law Λ n) := (integrable_const _).indicator hm
  have h (z : Block n) : d ≤ gain Λ z 0 x + E.indicator (fun _ => H) z := by
    by_cases he : z ∈ E
    · rw [Set.indicator_of_mem he]
      have hl := gain_lower Λ z 0 x
      rw [sub_zero] at hl
      have hu : (x.natAbs:ℝ) ≤ Λ := by exact_mod_cast abs_cast_iff.mp hx
      unfold H
      linarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) Λ)]
    rw [Set.indicator_of_notMem he,add_zero]
    exact le_of_not_gt he
  have ht := integral_mono (integrable_const d) ((gain_integrable Λ 0 x (law Λ n)).add hi) h
  simp only [Pi.add_apply] at ht
  rw [integral_const,probReal_univ,one_smul,integral_add (gain_integrable Λ 0 x (law Λ n)) hi,
    integral_indicator hm,setIntegral_const,smul_eq_mul] at ht
  exact ht.trans (add_le_add_right (mul_le_mul_of_nonneg_right hf hH) _)

theorem block_time (hΛ : 0 < Λ) :
    (↑(Λ*Λ^10):ℝ)*(tau Λ:ℝ) = Λ := by
  rw [Nat.cast_mul,Nat.cast_pow,mul_assoc,mul_comm ((Λ:ℝ)^10),tau_mul hΛ,mul_one]

theorem mean_block_lower (hq : q < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Λ : ℕ in atTop, ∀ x : ℤ, |(x:ℝ)| ≤ q*Λ →
      scoreShape x Λ ≤ mean Λ (Λ*Λ^10) x + C*shapeError Λ + (C+442)*(1+speed) := by
  obtain ⟨C,hC,h⟩ := good_block hq
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with Λ hΛ hn x hx
  have hp : 1 ≤ (Λ:ℝ) := by exact_mod_cast hn
  have ht : 0 < (Λ:ℝ) := by linarith
  have hs := speed_pos
  have hx' := hx.trans (mul_le_of_le_one_left ht.le hq.le)
  have hd : scoreShape x Λ - C*shapeError Λ ≤ speed*Λ := by
    have hu := (scoreShape_spec ht hx').2.1
    exact (sub_le_self _ (mul_nonneg hC.le (sqrt_nonneg _))).trans hu
  have hb := mean_from_failure hx' hd (hΛ x hx)
  have hh : (C+442)/(Λ:ℝ)^3 * (speed*Λ + Λ^2) ≤ (C+442)*(1+speed) := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith [mul_le_mul_of_nonneg_left (le_self_pow₀ hp (by norm_num : (3:ℕ) ≠ 0)) hs.le,
      pow_le_pow_right₀ hp (by decide : 2 ≤ 3)]
  linarith

theorem meshRoot_bounds :
    ∀ᶠ Λ : ℕ in atTop, 1 ≤ (Λ:ℝ)*√(meshError Λ) ∧
      shapeError Λ ≤ 2*Λ*√(meshError Λ) ∧ meshError Λ ≤ √(meshError Λ) := by
  filter_upwards [meshError_large,meshError_zero.eventually_le_const zero_lt_one,
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2:ℝ))] with Λ h hl hΛ
  have hp : 0 < (Λ:ℝ) := by linarith
  have hn := (inv_pos.mpr hp).le.trans h
  have hs : meshError Λ ≤ √(meshError Λ) :=
    le_sqrt_of_sq_le (by nlinarith)
  refine ⟨?_,?_,hs⟩
  · exact (mul_inv_cancel₀ hp.ne').ge.trans (mul_le_mul_of_nonneg_left (h.trans hs) hp.le)
  apply sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,sq_sqrt hn,log_mul (by norm_num) hp.ne',meshError]
  have he : (2*(Λ:ℝ))^2 * (log Λ / Λ) = Λ * (4*log Λ) := by field_simp; ring
  rw [he]
  apply mul_le_mul_of_nonneg_left _ hp.le
  linarith [log_le_log (by norm_num) hΛ,log_nonneg (by linarith : (1:ℝ) ≤ Λ)]


theorem shape_on_grid (hq : q < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Λ : ℕ in atTop, ∀ x : ℤ, |(x:ℝ)| ≤ q*Λ →
      profile (x/Λ) ≤ shape Λ (x/Λ) + C*√(meshError Λ) := by
  obtain ⟨C,hC,h⟩ := mean_block_lower hq
  have hs := speed_pos
  refine ⟨2*C+(C+442)*(1+speed),by positivity,?_⟩
  filter_upwards [h,meshRoot_bounds,eventually_ge_atTop 1] with Λ hΛ hE hn x hx
  have hp : (1:ℝ) ≤ Λ := by exact_mod_cast hn
  have ht : 0 < (Λ:ℝ) := by linarith
  have hi : x.natAbs ≤ Λ*Λ^10 := by
    apply (attainable_iff hn (by positivity)).mp
    rw [block_time hn,abs_div,abs_of_pos ht,div_le_iff₀ ht]
    exact hx.trans (mul_le_mul_of_nonneg_right (hq.le.trans (one_le_pow₀ hp)) ht.le)
  have hm := mean_le_shape hn (by positivity) hi
  rw [block_time hn] at hm
  have h₀ := mul_le_mul_of_nonneg_left hE.2.1 hC.le
  have h₁ := mul_le_mul_of_nonneg_left hE.1 (by positivity : 0 ≤ (C+442)*(1+speed))
  have hh := hΛ x hx
  rw [scoreShape] at hh
  apply le_of_mul_le_mul_left _ ht
  linarith


theorem shape_lower (hq : q < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Λ : ℕ in atTop, ∀ u : ℝ, |u| ≤ q →
      profile u ≤ shape Λ u + C*√(meshError Λ) := by
  obtain ⟨r,hr,h₁⟩ := exists_between hq
  obtain ⟨C,hC,h⟩ := shape_on_grid h₁
  have hs := speed_pos
  have hp := sub_pos.mpr h₁
  let D := speed/(1-r)
  have hd : 0 < D := by unfold D; positivity
  refine ⟨C+D,by positivity,?_⟩
  filter_upwards [h,meshRoot_bounds,eventually_ge_atTop 1,
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/(r-q)))]
    with Λ hΛ hE hn hg u hu
  have hL : 1 ≤ (Λ:ℝ) := by exact_mod_cast hn
  have ht : 0 < (Λ:ℝ) := by linarith
  have hg' : 1 ≤ (r-q)*Λ := by
    rw [mul_comm]; exact (div_le_iff₀ (sub_pos.mpr hr)).mp hg
  have close (x : ℤ) (hx : |u*Λ - (x:ℝ)| ≤ 1) :
      (x:ℝ)/Λ ∈ Set.Icc (-((Λ:ℝ)^10)) ((Λ:ℝ)^10) ∧
      profile u - (C+D)*√(meshError Λ) ≤ shape Λ (x/Λ) := by
    have hb : |(x:ℝ)| ≤ r*Λ := by
      have ha := abs_sub (u*Λ) (u*Λ-x)
      rw [sub_sub_cancel,abs_mul,abs_of_pos ht] at ha
      linarith [mul_le_mul_of_nonneg_right hu ht.le]
    have hv : |(x:ℝ)/Λ| ≤ r := by rw [abs_div,abs_of_pos ht,div_le_iff₀ ht]; exact hb
    refine ⟨abs_le.mp (hv.trans (h₁.le.trans (one_le_pow₀ hL))),?_⟩
    have he : |u - (x:ℝ)/Λ| ≤ √(meshError Λ) := by
      rw [← mul_div_cancel_right₀ u ht.ne',← sub_div,abs_div,abs_of_pos ht,div_le_iff₀ ht,
        mul_comm (√_)]
      exact hx.trans hE.1
    have hl := (profile_difference h₁ hv (hu.trans hq.le)).trans
      (mul_le_mul_of_nonneg_left he hd.le)
    change profile u - profile (x/Λ) ≤ D*√(meshError Λ) at hl
    linarith [hΛ x hb]
  let x := ⌊u*Λ⌋
  have hl : (x:ℝ) ≤ u*Λ := Int.floor_le _
  have hu' : u*Λ < (x:ℝ) + 1 := Int.lt_floor_add_one _
  obtain ⟨hxl,hyl⟩ := close x (by rw [abs_le]; constructor <;> linarith)
  obtain ⟨hxr,hyr⟩ := close (x+1) (by push_cast; rw [abs_le]; constructor <;> linarith)
  have hmem : u ∈ Set.Icc ((x:ℝ)/Λ) (((x+1:ℤ):ℝ)/Λ) := by
    exact ⟨(div_le_iff₀ ht).mpr hl,(le_div_iff₀ ht).mpr (by push_cast; exact hu'.le)⟩
  apply sub_le_iff_le_add.mp
  exact (le_min hyl hyr).trans ((shape_concave hn).min_le_of_mem_Icc hxl hxr hmem)

end
end KPZ.Penalty
