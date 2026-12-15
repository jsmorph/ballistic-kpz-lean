module

public import KPZ.Turns.Comparison

@[expose] public section

namespace KPZ.Turns

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real PressureBlocks PressureBlocks.Dyad
open scoped Witness

variable {α δ η q M : ℝ} {T : ℕ}

variable {i n h J k : ℕ} {a ε : ℝ}

theorem length_split (hk : 3 ≤ k) (hi : k < i) (J : ℕ) :
    ∃ n h : ℕ, 0 < h ∧ h ≤ duration i ∧ h ≤ n ∧
      1/4*2^i ≤ (n:ℝ) ∧ n ≤ 2^J*duration i ∧
      total n h = duration (i+J) ∧ (h:ℝ) = (1/2^k)*2^i := by
  let h := duration (i-k)
  let H := duration (i+J)
  have hh : 2^k*h = duration i := by unfold h duration; rw [← pow_add,Nat.add_sub_of_le hi.le]
  have hs : 8*h ≤ duration i := by
    rw [← hh]
    exact Nat.mul_le_mul_right h (show (2:ℕ)^3 ≤ 2^k from Nat.pow_le_pow_right (by decide) hk)
  have hH : duration i ≤ H := Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  have he : H = 2*duration (i+J-1) := by
    unfold H duration
    rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  have he' : h = 2*duration (i-k-1) := by
    unfold h duration
    rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  let n := duration (i+J-1)-3*duration (i-k-1)
  refine ⟨n,h,duration_pos _,by omega,by unfold n; omega,?_,?_,by unfold total n; omega,?_⟩
  · rw [one_div,← div_eq_inv_mul,div_le_iff₀' (by norm_num),← cast_duration]
    exact_mod_cast (show duration i ≤ 4*n by unfold n; omega)
  · rw [duration,← pow_add,Nat.add_comm]
    change n ≤ H
    unfold n
    omega
  rw [one_div,← div_eq_inv_mul,eq_div_iff (by positivity),← cast_duration,mul_comm]
  exact_mod_cast hh

theorem choose_length (A : Setup α) (hε : 0 < ε) :
    ∃ k : ℕ, 3 ≤ k ∧ A.D*(1/(2:ℝ)^k)^α ≤ ε := by
  have ht : Tendsto (fun k : ℕ => 1/(2:ℝ)^k) atTop (𝓝 0) :=
    by
      have he : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
      simpa only [one_div,Function.comp_def] using he.comp
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2))
  have hs := (ht.rpow_const (Or.inr A.alpha.le)).const_mul A.D
  rw [zero_rpow A.alpha.ne',mul_zero] at hs
  obtain ⟨k,h₀,h₁⟩ := ((eventually_ge_atTop 3).and (hs.eventually (gt_mem_nhds hε))).exists
  exact ⟨k,h₀,h₁.le⟩

theorem prescribed_gap (A : Setup α) (hε : 0 < ε) (hM : 0 < M) (J : ℕ) :
    ∃ ζ : ℝ, 0 < ζ ∧ ζ ≤ 1 ∧ ∀ᶠ i : ℕ in atTop, ∃ n h : ℕ,
      1/4*2^i ≤ (n:ℝ) ∧ n ≤ 2^J*duration i ∧ total n h = duration (i+J) ∧
      M*amplitude α i ≤ speed*h ∧ M*amplitude α i ≤ speed*n ∧
      ∀ w : ℤ, (w:ℝ) ≤ ζ*Dyad.radius α i → ∀ x y : ℤ, |y-x| ≤ 2*w →
        (∫ ξ, costGap h (amplitude α i) x y ξ ∂clocks h) ≤ ε := by
  obtain ⟨k,hk,hc⟩ := choose_length A hε
  let δ := 1/(2:ℝ)^k
  let ζ := min 1 (A.ρ*δ/2)
  have hδ : 0 < δ := by unfold δ; positivity
  have hρ := A.rho
  have hζ : 0 < ζ := by unfold ζ; positivity
  have hv := speed_pos
  refine ⟨ζ,hζ,min_le_left _ _,?_⟩
  filter_upwards [eventually_gt_atTop k,(price_limit A.half).eventually
    (gt_mem_nhds (by positivity : 0 < speed*δ/M))] with i hi hp
  obtain ⟨n,h,hh,hh',hm,hn,hn',he,he'⟩ := length_split hk hi J
  change (h:ℝ) = δ*2^i at he'
  have hb : M*amplitude α i ≤ speed*h := by
    rw [price,div_lt_div_iff₀ (by positivity) hM] at hp
    rw [he',← mul_assoc,mul_comm M]
    exact hp.le
  refine ⟨n,h,hn,hn',he,hb,hb.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) hv.le),?_⟩
  intro w hw x y hxy
  have ha := amplitude_pos α i
  apply (costGap_mean ha hh _ _).trans
  rw [div_le_iff₀ ha]
  have hx : |((y-x:ℤ):ℝ)| ≤ A.ρ*h*angle α i := by
    have ht : |((y-x:ℤ):ℝ)| ≤ 2*(w:ℝ) := by exact_mod_cast hxy
    have hz : 2*ζ ≤ A.ρ*δ := by linarith only [show ζ ≤ A.ρ*δ/2 from min_le_right _ _]
    have hr := mul_le_mul_of_nonneg_right hz (Dyad.radius_pos α i).le
    rw [he']
    unfold Dyad.radius at hr hw
    linarith only [ht,hw,hr]
  apply (A.bound _ _ hh hh' _ hx).trans
  rw [he',mul_div_cancel_right₀ _ (by positivity)]
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right hc ha.le

end
end KPZ.Turns
