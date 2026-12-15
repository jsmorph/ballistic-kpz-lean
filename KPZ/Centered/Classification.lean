module

public import KPZ.Centered.Regime

@[expose] public section

namespace KPZ.Centered

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields Fields.Contact PressureBlocks.Dyad Real

def reference (t : ℝ≥0) (x : ℤ) :=
  if |(x:ℝ)| ≤ t/2 then B t x else speed*t

theorem reference_lower (t : ℝ≥0) (x : ℤ) : B t x ≤ reference t x := by
  unfold reference
  split
  · exact le_rfl
  exact B_upper _ _

theorem reference_upper (t : ℝ≥0) (x : ℤ) : reference t x ≤ speed*t := by
  unfold reference
  split
  · exact B_upper _ _
  exact le_rfl

namespace Regime

variable (R : Regime)

private def D := 2*(R.A.D+speed+1)

private theorem dpos : 0 < R.D := by
  have := R.A.D_pos
  have := speed_pos
  unfold D
  positivity

private theorem central : ∀ᶠ j : ℕ in atTop, ∀ t : ℝ≥0, (2:ℝ)^j ≤ t → ∀ x : ℤ,
    |(x:ℝ)| ≤ R.A.ρ/8*t*angle R.α j → reference t x ≤ R.D*t*price R.α j := by
  filter_upwards [mean_at_angle R.A] with j h t ht x hx
  have h₀ : R.A.ρ * angle R.α j ≤ 1 :=
    (mul_le_of_le_one_left (angle_pos _ _).le R.A.rho_le).trans (angle_one _ _)
  have h₁ : |(x:ℝ)| ≤ t/2 := by
    linarith only [hx,mul_le_mul_of_nonneg_right h₀ t.coe_nonneg,t.coe_nonneg]
  rw [reference,ite_eq_left h₁]
  exact (le_add_of_nonneg_right zero_le_one).trans (h t (by linarith [t.coe_nonneg]) x
    (hx.trans (le_add_of_nonneg_right zero_le_one)))

private theorem first_angle {t : ℝ≥0} {x : ℤ} {j m : ℕ} (hjm : j ≤ m)
    (ht : (2:ℝ)^m ≤ t) (hh : ∀ i ≥ j, ∀ t : ℝ≥0, (2:ℝ)^i ≤ t → ∀ x : ℤ,
      |(x:ℝ)| ≤ R.A.ρ/8*t*angle R.α i → reference t x ≤ R.D*t*price R.α i)
    (hx : R.A.ρ/8*t*angle R.α m ≤ |(x:ℝ)|) :
    ∃ i : ℕ, j ≤ i ∧ i ≤ m ∧ R.A.ρ/8*t*angle R.α i ≤ |(x:ℝ)| ∧
      reference t x ≤ (speed/price R.α j+2*R.D)*t*price R.α i := by
  have hs : ∃ i : ℕ, j ≤ i ∧ R.A.ρ/8*t*angle R.α i ≤ |(x:ℝ)| := ⟨m,hjm,hx⟩
  let i := Nat.find hs
  have hi : i ≤ m := Nat.find_min' hs ⟨hjm,hx⟩
  obtain ⟨hji,hy⟩ := Nat.find_spec hs
  refine ⟨i,hji,hi,hy,?_⟩
  have hp := price_pos R.α j
  have hd := R.dpos
  have hv := speed_pos
  rcases eq_or_lt_of_le (show j ≤ i from hji) with he|he
  · rw [← he]
    apply (reference_upper t x).trans
    calc
      _ = speed/price R.α j*t*price R.α j := by field_simp
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
  have hj : j ≤ i-1 := by omega
  have hh' : |(x:ℝ)| ≤ R.A.ρ/8*t*angle R.α (i-1) := by
    exact le_of_not_gt (fun h => Nat.find_min hs (show i-1 < i by omega) ⟨hj,h.le⟩)
  have hb := hh _ hj t ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show i-1 ≤ m by omega)).trans ht) x hh'
  have he' := R.price_comparison (i-1) 1
  rw [Nat.sub_add_cancel (by omega),pow_one] at he'
  apply hb.trans
  have ht' := t.coe_nonneg
  have hc := price_pos R.α i
  linarith only [mul_le_mul_of_nonneg_left he' (mul_nonneg hd.le ht'),
    show 0 ≤ speed/price R.α j*t*price R.α i by positivity]

theorem classification {L : ℝ} (hL : 0 < L) (j₀ : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ x : ℤ,
      reference t x ≤ C * beta t ∨
        ∃ j : ℕ, j₀ ≤ j ∧ (2:ℝ)^j ≤ t ∧ L*t*angle R.α j ≤ |(x:ℝ)| ∧
          reference t x ≤ C*t*price R.α j := by
  have hρ := R.A.rho
  obtain ⟨J,hJ⟩ := R.angle_drop (show 0 < 8*L/R.A.ρ by positivity)
  obtain ⟨j,hj⟩ := eventually_atTop.mp (R.central.and (hJ.and (R.envelope.and
    (eventually_ge_atTop j₀))))
  have hd := R.dpos
  have hp := price_pos R.α j
  have hv := speed_pos
  have hk := zero_lt_one.trans_le R.hK
  let c := speed / price R.α j + 2*R.D
  let C := 1 + R.D * 2^J * (2*R.K) + c * 2^J
  have hc : 0 < c := by unfold c; positivity
  have hC : 1 ≤ C := by
    unfold C
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  refine ⟨C,hC,?_⟩
  filter_upwards [dyadic_time (j+J)] with t ht x
  obtain ⟨n,hn,ht,ht'⟩ := ht
  let m := n-J
  have hmn : m+J = n := by unfold m;omega
  have hjm : j ≤ m := by unfold m;omega
  have hmt : (2:ℝ)^m ≤ t := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (by omega : m ≤ n)).trans ht
  rcases le_total |(x:ℝ)| (R.A.ρ/8*t*angle R.α m) with hx|hx
  · left
    have h := (hj m hjm).1 t hmt x hx
    have h₁ := R.price_comparison m J
    rw [hmn] at h₁
    have h₂ := R.top_price (hj n (by omega)).2.2.1 ht ht'
    have hc' : R.D*2^J*(2*R.K) ≤ C := by unfold C; linarith [show 0 ≤ c*2^J by positivity]
    apply h.trans
    apply le_trans _ (mul_le_mul_of_nonneg_right hc' (beta_pos _).le)
    linarith only [mul_le_mul_of_nonneg_left h₁ (mul_nonneg hd.le t.coe_nonneg),
      mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ R.D*2^J)]
  right
  obtain ⟨i,hi,hi',hx,h⟩ := R.first_angle hjm hmt (fun i hi => (hj i hi).1) hx
  have h₁ := (hj i hi).2.1
  rw [div_mul_eq_mul_div,div_le_iff₀ hρ] at h₁
  refine ⟨i+J,le_trans (hj i hi).2.2.2 (by omega),?_,?_,?_⟩
  · exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show i+J ≤ n by omega)).trans ht
  · linarith only [hx,mul_le_mul_of_nonneg_right h₁ t.coe_nonneg]
  have h₂ : c*2^J ≤ C := by unfold C;exact le_add_of_nonneg_left (by positivity)
  apply h.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ t.coe_nonneg)
    (price_pos _ _).le)
  change c*t*price R.α i ≤ _
  linarith only [mul_le_mul_of_nonneg_left (R.price_comparison i J) (mul_nonneg hc.le t.coe_nonneg)]

end Regime

namespace Regime

variable (R : Regime)
include R

theorem mean_shape :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ s : ℝ≥0 in atTop, ∀ t : ℝ≥0, s ≤ t → (t:ℝ) ≤ 2*s →
      ∀ x : ℤ, |(x:ℝ)| ≤ t → B s x ≤ C * (t*loss ((x:ℝ)/t)+beta t) := by
  have hℓ : 0 < loss 1 := R.A.hl.trans_le
    (loss_mono ⟨by norm_num,by norm_num⟩ ⟨by norm_num,le_rfl⟩ (by norm_num))
  obtain ⟨j₀,hj⟩ := eventually_atTop.mp ((price_limit (α := R.α) R.A.half).eventually
    (gt_mem_nhds hℓ))
  obtain ⟨C,hC,h⟩ := R.classification (by norm_num : (0:ℝ)<2) j₀
  have hc := zero_le_one.trans hC
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with s h hs t ht ht' x hx
  have hp := NNReal.coe_pos.mpr (hs.trans_le ht)
  have hz : |(x:ℝ)/t| ≤ 1 := by rwa [abs_div,abs_of_pos hp,div_le_one hp]
  apply (reference_lower _ _).trans
  rcases h x with h|⟨i,hi,_,hy,h⟩
  · exact h.trans (mul_le_mul_of_nonneg_left ((beta_mono hs ht).trans
      (le_add_of_nonneg_left (mul_nonneg hp.le (loss_nonneg hz)))) hc)
  have hu : angle R.α i ≤ |(x:ℝ)/t| := by
    rw [abs_div,abs_of_pos hp,le_div_iff₀ hp]
    linarith only [hy,mul_le_mul_of_nonneg_right ht' (angle_pos R.α i).le]
  have hp' : price R.α i ≤ loss ((x:ℝ)/t) := by
    have hd := loss_mono ⟨(angle_pos R.α i).le,angle_one _ _⟩ ⟨abs_nonneg _,hz⟩ hu
    rw [loss_abs] at hd
    exact (loss_width (price_pos R.α i).le (show price R.α i < loss 1 from hj i hi).le).ge.trans hd
  rw [mul_assoc] at h
  exact h.trans (mul_le_mul_of_nonneg_left ((mul_le_mul (NNReal.coe_le_coe.mpr ht)
    hp' (price_pos _ _).le hp.le).trans (le_add_of_nonneg_right (beta_pos _).le)) hc)

theorem compare_mean :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ s : ℝ≥0 in atTop, ∀ t : ℝ≥0, s ≤ t → (t:ℝ) ≤ 2*s →
      ∀ x : ℤ, |(x:ℝ)| ≤ t/2 → B s x ≤ C * (B t x + beta t) := by
  obtain ⟨C,hC,h⟩ := R.mean_shape
  have hq : (1/2:ℝ) < 1 := by norm_num
  obtain ⟨T,hT⟩ := eventually_atTop.mp (Fields.mean_lower hq)
  refine ⟨2*C,by linarith,?_⟩
  filter_upwards [h,eventually_ge_atTop T] with s h hs t ht ht' x hx
  have he := hT t (hs.trans ht) x (by linarith)
  have hh : exp (-(reachRate (1/2)/2)*(t:ℝ)) ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (half_pos (reachRate_pos hq)).le)
      t.coe_nonneg)
  apply (h t ht ht' x (by linarith [t.coe_nonneg])).trans
  rw [mul_comm 2,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hC)
  linarith only [he,hh,B_nonneg t x,beta_one_le t]

end Regime

end
end KPZ.Centered
