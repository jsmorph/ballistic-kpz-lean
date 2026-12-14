module

public import KPZ.MeshMass
public import KPZ.TiltDual

@[expose] public section

namespace KPZ.Penalty

open MeasureTheory Real Filter Topology
noncomputable section

variable {Λ : ℕ} {p z R K P : ℝ}

theorem bestMean_jensen (Λ : ℕ) (p : ℝ) (hz : 0 ≤ z) (n : ℕ) :
    exp (z * bestMean Λ n p) ≤ partition Λ p z n := by
  obtain ⟨x,hx,he⟩ := bestMean_attained Λ n p
  have hi := tilt_integrable Λ 0 p (law Λ n)
  have h₁ : bestMean Λ n p ≤ ∫ u, tilt Λ u 0 p ∂law Λ n := by
    have h₂ := gain_integrable Λ 0 x (law Λ n)
    rw [he,mean]
    have eq : (∫ u, gain Λ u 0 x + p*x ∂law Λ n) =
        (∫ u, gain Λ u 0 x ∂law Λ n) + p*x := by
      rw [integral_add h₂ (integrable_const _),integral_const,probReal_univ,one_smul]
    rw [← eq]
    apply integral_mono (h₂.add (integrable_const _)) hi
    intro u
    simpa using gain_le_tilt Λ u p (x := 0) (y := x) (by simpa)
  have h := convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
    (Eventually.of_forall fun _ => Set.mem_univ _) (hi.const_mul z) (tiltExp_integrable Λ p z 0 n)
  rw [integral_const_mul] at h
  exact (exp_monotone (mul_le_mul_of_nonneg_left h₁ hz)).trans h

theorem V_le_of_partition (hΛ : 0 < Λ) (hz : 0 ≤ z) (hK : 0 < K)
    (h : ∀ n, partition Λ p z n ≤ K * exp (R*(n*(tau Λ:ℝ)))) :
    z * V Λ p ≤ R := by
  have hτ := tau_real_pos hΛ
  have ht := ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hτ).const_div_atTop (log K)
  have hv := (bestMean_speed hΛ p).const_mul z
  have hu := ht.add_const R
  rw [zero_add] at hu
  apply le_of_tendsto_of_tendsto hv hu
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h₁ := (bestMean_jensen Λ p hz n).trans (h n)
  rw [← exp_log hK,← exp_add,exp_le_exp] at h₁
  have hn' : 0 < (n:ℝ)*(tau Λ:ℝ) := by positivity
  rw [← mul_div_assoc,div_le_iff₀ hn',add_mul,div_mul_cancel₀ _ hn'.ne']
  exact h₁

theorem V_exp_bound (hΛ : 0 < Λ) (hz : 0 < z)
    (h : mass (z^2) * penaltyFactor Λ p z ≤ z^2 * (tau Λ:ℝ)) :
    z*V Λ p ≤ exp (z*dual p + z^2)-1 + z^2 := by
  have he := sq_pos_of_pos hz
  apply V_le_of_partition hΛ hz.le (mass_pos he)
  intro n
  refine (partition_bound Λ p hz.le he n).trans ?_
  apply mul_le_mul_of_nonneg_left _ (mass_pos he).le
  rw [mul_left_comm,exp_nat_mul]
  have h₁ : 1 ≤ ordinaryFactor Λ p z (z^2) := by
    have := dual_pos p
    exact one_le_exp (mul_nonneg (sub_nonneg.mpr (one_le_exp (by positivity))) (by positivity))
  have h₂ := mul_le_mul_of_nonneg_left (add_one_le_exp (z^2*(tau Λ:ℝ))) (zero_le_one.trans h₁)
  apply pow_le_pow_left₀ (add_nonneg (zero_le_one.trans h₁)
    (mul_nonneg (mass_pos he).le (by unfold penaltyFactor; positivity)))
  rw [add_mul,exp_add]
  apply le_trans _ h₂
  have h₃ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ z^2 * (tau Λ:ℝ) by positivity)
  linarith


def meshError (Λ : ℕ) := log (Λ:ℝ) / Λ

theorem meshError_zero : Tendsto meshError atTop (𝓝 0) :=
  isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop

theorem meshError_large :
    ∀ᶠ Λ : ℕ in atTop, (Λ:ℝ)⁻¹ ≤ meshError Λ := by
  filter_upwards [(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop 1)] with Λ hΛ
  rw [meshError,← one_div]
  exact div_le_div_of_nonneg_right hΛ (by positivity)

theorem V_upper (P : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Λ : ℕ in atTop, ∀ p : ℝ, |p| ≤ P →
      V Λ p ≤ tiltSpeed p + C * meshError Λ := by
  let D := speed + |P| + 1
  have hs := speed_pos
  have hD : 0 < D := by unfold D; positivity
  refine ⟨100*(2 + D^2),by positivity,?_⟩
  have ht := (meshError_zero.const_mul 100).mul_const D
  rw [mul_zero,zero_mul] at ht
  filter_upwards [meshError_large,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (4*(2+speed)^2)),tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2*P)),eventually_ge_atTop 1,
    ht.eventually (gt_mem_nhds zero_lt_one)] with Λ hE hC hP hΛ hsmall
  intro p hp
  let z := 100 * meshError Λ
  have hΛ' : 0 < Λ := hΛ
  have hb : (Λ:ℝ)⁻¹ ≤ z := by unfold z; linarith [inv_pos.mpr (by positivity : 0 < (Λ:ℝ))]
  have hz : 0 < z := lt_of_lt_of_le (by positivity) hb
  have h₁ : z*D < 1 := hsmall
  have h₂ : z ≤ 1 := by
    have : 1 ≤ D := by unfold D; linarith [abs_nonneg P]
    linarith [mul_le_mul_of_nonneg_left this hz.le]
  have h₃ : dual p ≤ speed + |P| := by
    have he := dual_lipschitz p 0
    rw [dual_zero,sub_zero] at he
    linarith [le_abs_self (dual p - speed),le_abs_self P]
  have hu : z*dual p + z^2 ≤ z*D := by
    unfold D
    linarith [mul_le_mul_of_nonneg_left h₃ hz.le,mul_le_mul_of_nonneg_left h₂ hz.le]
  have hu' : 0 ≤ z*dual p + z^2 := by have := dual_pos p; positivity
  have hf := penalty_small (Λ := Λ) (by exact_mod_cast hΛ) hC (p := p) (by linarith)
    (z := z) (by rw [mul_div_assoc]; rfl) hb
  have hj := Target.exp_quadratic (show |z*dual p + z^2| ≤ 1 by
    rw [abs_of_nonneg hu']; exact hu.trans h₁.le)
  have hsq := pow_le_pow_left₀ hu' hu 2
  rw [tiltSpeed_eq,show 100*(2+D^2) * meshError Λ = (2+D^2)*z by unfold z; ring]
  apply le_of_mul_le_mul_left _ hz
  linarith [V_exp_bound hΛ' hz hf]


theorem slopePlus_bound {u q : ℝ} (hq : q < 1) (hu : |u| ≤ q) :
    |slopePlus u| ≤ speed/(1-q) := by
  have h := hu.trans_lt hq
  have hm : slopePlus u ∈ Set.Icc (slopePlus u) (slopeMinus u) := ⟨le_rfl,slope_order h⟩
  have hl := profile_upper h.le
  have hr : -(slopePlus u * u) ≤ |slopePlus u| * q :=
    (neg_le_abs _).trans (by rw [abs_mul]; gcongr)
  rw [le_div_iff₀ (by linarith)]
  rcases le_total 0 (slopePlus u) with hs|hs
  · have hh : |(-1:ℝ)| ≤ 1 := by simp
    rw [abs_of_nonneg hs] at hr ⊢
    linarith [profile_nonneg hh, support_line h hm hh]
  · have hh : |(1:ℝ)| ≤ 1 := by simp
    rw [abs_of_nonpos hs] at hr ⊢
    linarith [profile_nonneg hh,support_line h hm hh]

theorem profile_difference {u v q : ℝ} (hq : q < 1) (hu : |u| ≤ q) (hv : |v| ≤ 1) :
    profile v - profile u ≤ speed/(1-q) * |v-u| := by
  have h := hu.trans_lt hq
  have hm : slopePlus u ∈ Set.Icc (slopePlus u) (slopeMinus u) := ⟨le_rfl,slope_order h⟩
  apply le_trans (b := slopePlus u * (v-u)) (by linarith [support_line h hm hv])
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (slopePlus_bound hq hu) (abs_nonneg _)

theorem shape_upper {q : ℝ} (hq : q < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Λ : ℕ in atTop, ∀ u : ℝ, |u| ≤ q →
      shape Λ u ≤ profile u + C * meshError Λ := by
  obtain ⟨C,hC,h⟩ := V_upper (speed/(1-q))
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with Λ hΛ h₁
  intro u hu
  have hv : |u| ≤ (Λ:ℝ)^10 :=
    (hu.trans hq.le).trans (one_le_pow₀ (by exact_mod_cast h₁))
  have hi := hu.trans_lt hq
  have h₂ := (le_V h₁ (-slopePlus u) hv).trans
    (hΛ _ (by rw [abs_neg]; exact slopePlus_bound hq hu))
  rw [tiltSpeed_support hi ⟨le_rfl,slope_order hi⟩] at h₂
  linarith

end
end KPZ.Penalty
