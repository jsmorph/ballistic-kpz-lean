module

public import KPZ.MeshComparison
public import KPZ.Road.Lift
public import KPZ.Road.Fixed

@[expose] public section

namespace KPZ.Road

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Penalty

variable {Λ n m R : ℕ} {x : ℤ} {b d c ε : ℝ}

theorem bridge_mean_from_failure (hm : m ≤ n) (hr : m ≤ R) (hx : |(x:ℝ)| ≤ m) (hd : d ≤ speed*m)
    (hf : (law Λ n).real {z | bridgeGain Λ z R x < d} ≤ b) :
    d ≤ bridgeMean Λ n R x + b * ((speed+Λ)*m) := by
  let E := {z : Block n | bridgeGain Λ z R x < d}
  let H := (speed+Λ)*m
  have hH : 0 ≤ H := by have := speed_pos; unfold H; positivity
  have h₁ := (abs_cast_iff.mp hx).trans hm
  have h₂ := (abs_cast_iff.mp hx).trans hr
  have hm : MeasurableSet E := measurableSet_lt (measurable_bridge _ _ _ _) measurable_const
  have hi : Integrable (E.indicator fun _ => H) (law Λ n) := (integrable_const _).indicator hm
  have h (z : Block n) : d ≤ bridgeGain Λ z R x + E.indicator (fun _ => H) z := by
    by_cases he : z ∈ E
    · rw [Set.indicator_of_mem he]
      have hl := bridge_lower Λ z h₁ h₂
      rw [cast_abs_int] at hl
      unfold H
      linarith [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) Λ)]
    rw [Set.indicator_of_notMem he,add_zero]
    exact le_of_not_gt he
  have hI := integrable_bridge Λ h₁ h₂
  have ht := integral_mono (integrable_const d) (hI.add hi) h
  simp only [Pi.add_apply] at ht
  rw [integral_const,probReal_univ,one_smul,integral_add hI hi,
    integral_indicator hm,setIntegral_const,smul_eq_mul] at ht
  exact ht.trans (add_le_add_right (mul_le_mul_of_nonneg_right hf hH) _)

theorem rare_error (hΛ : 0 < Λ) (hm : m ≤ Λ) (hc : c ≤ 1) (hl : 3*log Λ ≤ c*m) :
    exp (-c*m) + exp (-(m:ℝ)) + m*(20*m+1:ℝ)^2/(Λ:ℝ)^10 ≤ 443/(Λ:ℝ)^3 := by
  have hp : 0 < (Λ:ℝ) := by positivity
  have hn : 1 ≤ (Λ:ℝ) := by exact_mod_cast hΛ
  have hx : (m:ℝ) ≤ Λ := by exact_mod_cast hm
  have he : exp (-c*m) ≤ 1/(Λ:ℝ)^3 := by
    rw [neg_mul,exp_neg,one_div]
    apply (inv_le_inv₀ (exp_pos _) (by positivity)).mpr
    have h := exp_monotone hl
    rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,exp_nat_mul,exp_log hp] at h
    exact h
  have he' : exp (-(m:ℝ)) ≤ 1/(Λ:ℝ)^3 :=
    (exp_monotone (by linarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) m)])).trans he
  have h₃ : m*(20*m+1:ℝ)^2 / (Λ:ℝ)^10 ≤ 441/(Λ:ℝ)^3 := by
    have hu : 20*(m:ℝ)+1 ≤ 21*Λ := by linarith
    apply le_trans (div_le_div_of_nonneg_right
      (mul_le_mul hx (pow_le_pow_left₀ (by positivity) hu 2) (by positivity) hp.le) (by positivity))
    have h₄ := one_le_pow₀ hn (n := 4)
    field_simp
    linarith
  apply (add_le_add (add_le_add he he') h₃).trans
  exact le_of_eq (by ring)

theorem rare_loss (he : 0 < ε) :
    ∀ᶠ Λ : ℕ in atTop, 443/(Λ:ℝ)^3 * (speed+Λ) ≤ ε := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [ht.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop (4430/ε))] with Λ hΛ he'
  have hp : 0 < (Λ:ℝ) := by linarith
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have h₁ : 4430 ≤ Λ*ε := (div_le_iff₀ he).mp he'
  have h₂ : (Λ:ℝ) ≤ (Λ:ℝ)^2 := by nlinarith
  linarith [speed_le_nine,mul_le_mul_of_nonneg_right h₁ (sq_nonneg (Λ:ℝ))]

theorem varying_mean (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ᶠ Λ : ℕ in atTop, ∀ m : ℕ, N ≤ m → m ≤ Λ →
      3*log Λ ≤ c*m → ∀ w : ℝ, w ≤ 199/200 → ∀ x : ℤ, |(x:ℝ)| ≤ w*m →
        m*(Penalty.shape Λ w-ε) ≤ bridgeMean Λ (m*Λ^10) (10*m+1) x := by
  have hq : (199:ℝ)/200 < 1 := by norm_num
  have hδ : 0 < ε/3 := by positivity
  obtain ⟨c,hc,h₀⟩ := reaches_exponential hq hδ
  obtain ⟨N,hN⟩ := eventually_atTop.mp h₀
  obtain ⟨C,_,hC⟩ := shape_comparison hq
  have ht := meshError_zero.sqrt.const_mul C
  rw [sqrt_zero,mul_zero] at ht
  refine ⟨min c 1,by positivity,N+1,?_⟩
  filter_upwards [hC,ht.eventually_le_const hδ,rare_loss hδ,eventually_gt_atTop 0]
    with Λ hC he' hR hΛ m hm hm' hl w hw x hx
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hx' := hx.trans (mul_le_mul_of_nonneg_right hw hp.le)
  have hx'' := hx'.trans (mul_lt_of_lt_one_left hp hq).le
  have hu : |(x:ℝ)/m| ≤ w := by rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]; exact hx
  have hs := (shape_inner hΛ (hw.trans hq.le) hu).trans
    (sub_le_iff_le_add.mp (abs_le.mp ((hC _ (hu.trans hw)).trans he')).2)
  have h₁ := bridge_failure hΛ (hN m (by omega) x hx')
  have h₂ := rare_error hΛ hm' (min_le_right c 1) hl
  have h₃ := exp_monotone (show -c*(m:ℝ) ≤ -(min c 1)*m by
    linarith [mul_le_mul_of_nonneg_right (min_le_left c 1) hp.le])
  have hh := bridge_mean_from_failure (m := m) (Nat.le_mul_of_pos_right _ (by positivity))
    (by omega) hx'' (show scoreShape x m-ε/3*m ≤ speed*m by
      linarith [(scoreShape_spec hp hx'').2.1,mul_pos hδ hp])
    (h₁.trans (show _ ≤ 443/(Λ:ℝ)^3 by linarith))
  unfold scoreShape at hh
  linarith [mul_le_mul_of_nonneg_left hs hp.le,mul_le_mul_of_nonneg_right hR hp.le]

end
end KPZ.Road
