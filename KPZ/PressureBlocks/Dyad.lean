module

public import KPZ.PressureBlocks.Central
public import KPZ.Fields.PriceIndex

@[expose] public section

namespace KPZ.PressureBlocks

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real

namespace Dyad

def duration (i : ℕ) : ℕ := 2^i
def radius (α : ℝ) (i : ℕ) := (2:ℝ)^i * angle α i

@[simp] theorem cast_duration (i : ℕ) : (duration i:ℝ) = 2^i := by simp [duration]
@[simp] theorem coe_duration (i : ℕ) : (duration i:ℝ≥0) = 2^i := by simp [duration]
theorem duration_pos (i : ℕ) : 0 < duration i := by unfold duration; positivity
theorem radius_pos (α : ℝ) (i : ℕ) : 0 < radius α i :=
  mul_pos (by positivity) (angle_pos _ _)

variable {α : ℝ}

theorem amplitude_large (hα : 0 < α) : Tendsto (amplitude α) atTop atTop := by
  apply tendsto_atTop_mono _ (tendsto_pow_atTop_atTop_of_one_lt (one_lt_rpow
    (by norm_num : (1:ℝ)<2) hα))
  intro i
  have h := (le_mul_of_one_le_right (by positivity :
    0 ≤ ((2:ℝ)^α)^i) (amplitude_one α 0)).trans (growth α 0 i)
  simpa using h

theorem radius_large (hα : 0 < α) (hα' : α ≤ 1/2) :
    Tendsto (radius α) atTop atTop := by
  apply tendsto_atTop_mono' _ _ ((amplitude_large hα).atTop_div_const speed_pos)
  filter_upwards [(price_limit hα').eventually (gt_mem_nhds speed_pos)] with i hi
  have hp : price α i/speed ≤ 1 := (div_le_iff₀ speed_pos).mpr (by simpa using hi.le)
  have he := abs_of_nonneg (div_nonneg (price_pos α i).le speed_pos.le)
  have hv : price α i/speed ≤ angle α i := by
    apply le_width ⟨div_nonneg (price_pos _ _).le speed_pos.le,hp⟩
    apply (loss_linear (he.le.trans hp)).trans
    rw [he,mul_div_cancel₀ _ speed_pos.ne']
  rw [radius,← div_le_iff₀' (by positivity),div_right_comm]
  exact hv

theorem beta_fraction (hα : 0 < α) (i s : ℕ) (hs : 0 < s) (hs' : s ≤ duration i) :
    beta s ≤ 2 * amplitude α i * ((s:ℝ)/2^i)^α := by
  have h := coefficient_scale zero_lt_one hα i s hs hs'
  rw [coefficient,one_mul,mul_one,div_mul_eq_mul_div,mul_div_assoc] at h
  rw [Real.div_rpow (Nat.cast_nonneg _) (by positivity)]
  exact h

structure Setup (α : ℝ) where
  hl : 0 < loss (1/4)
  alpha : 0 < α
  half : α ≤ 1/2
  ρ : ℝ
  D : ℝ
  rho : 0 < ρ
  rho_le : ρ ≤ 1
  hD : 1 ≤ D
  bound : ∀ i s : ℕ, 0 < s → s ≤ duration i → ∀ x : ℤ,
    |(x:ℝ)| ≤ ρ*s*angle α i →
      B s x + beta s * exp 1 ≤ D*amplitude α i*((s:ℝ)/2^i)^α

theorem setup (hl : 0 < loss (1/4)) (hα : 0 < α) (hα' : α ≤ 1/2) : Nonempty (Setup α) := by
  obtain ⟨ρ,D,hρ,hD,h⟩ := dyadic_centers hl hα (hα'.trans (by norm_num))
  refine ⟨⟨hl,hα,hα',min ρ 1,D+2*exp 1,lt_min hρ zero_lt_one,min_le_right _ _,
    by linarith [add_one_le_exp 1],?_⟩⟩
  intro i s hs hs' x hx
  have hx' := hx.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)) (angle_pos _ _).le)
  linarith only [h i s hs hs' x hx',mul_le_mul_of_nonneg_right
    (beta_fraction hα i s hs hs') (exp_pos 1).le]

namespace Setup

variable (A : Setup α)

theorem D_pos : 0 < A.D := zero_lt_one.trans_le A.hD

theorem cost {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i : ℕ in atTop, ∀ s : ℕ, δ*2^i ≤ (s:ℝ) → s ≤ duration i →
      ∀ x y : ℤ, |(y:ℝ)-x| ≤ A.ρ*s*angle α i →
      1/2 ≤ (clocks s).real (offer s x y (2*A.D*amplitude α i)) := by
  have hv := speed_pos
  have hd := A.D_pos
  filter_upwards [(price_limit A.half).eventually
    (gt_mem_nhds (show 0 < speed*δ/(2*A.D) by positivity))] with i hi s hs hs' x y hx
  have hs₀ : 0 < (s:ℝ) := lt_of_lt_of_le (by positivity) hs
  have ha := amplitude_pos α i
  apply offer_half (by exact_mod_cast hs₀) (by positivity)
  · rw [NNReal.coe_natCast]
    apply le_trans _ (mul_le_mul_of_nonneg_left hs hv.le)
    rw [← mul_assoc,← le_div_iff₀' (by positivity),← div_mul_eq_mul_div]
    exact (div_le_iff₀ (by positivity : 0 < (2:ℝ)^i)).mp hi.le
  apply (A.bound _ _ (by exact_mod_cast hs₀) hs' _ (by rw [Int.cast_sub]; exact hx)).trans
  have hp : (s:ℝ)/2^i ≤ 1 := by
    rw [div_le_iff₀ (by positivity),one_mul,← cast_duration]
    exact Nat.cast_le.mpr hs'
  have hr := Real.rpow_le_rpow (by positivity) hp A.alpha.le
  rw [one_rpow] at hr
  exact (mul_le_of_le_one_right (by positivity) hr).trans (by linarith)


theorem vertical :
    ∀ᶠ i : ℕ in atTop, ∀ s : ℕ, (2:ℝ)^i/2 ≤ s → s ≤ 2*duration i →
      ∀ x : ℤ, 1/2 ≤ (clocks s).real (offer s x x (4*A.D*amplitude α i)) := by
  have he : Tendsto (fun i : ℕ => i+1) atTop atTop := tendsto_add_atTop_nat 1
  filter_upwards [he.eventually (A.cost (by norm_num : (0:ℝ) < 1/4))] with i h s hs hs' x
  have hd := A.rho
  have ha := angle_pos α (i+1)
  have hh := h s (by rw [pow_succ]; linarith) (by simpa only [duration,pow_succ' 2 i] using hs')
    x x (by rw [sub_self,abs_zero]; positivity)
  apply hh.trans
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro ω ⟨D,k,hl,hk⟩
  refine ⟨D,k,hl,?_⟩
  linarith only [hk,mul_le_mul_of_nonneg_left (slow_growth (A.half.trans (by norm_num)) i) A.D_pos.le]

theorem double_mean (i : ℕ) :
    B (2*duration i:ℕ) 0 + beta (2*duration i:ℕ)*exp 1 ≤ 2*A.D*amplitude α i := by
  have hd := A.rho
  have ha := angle_pos α (i+1)
  have h := A.bound (i+1) (duration (i+1)) (duration_pos _) le_rfl 0
    (by rw [Int.cast_zero,abs_zero]; positivity)
  rw [cast_duration,div_self (by positivity),one_rpow,mul_one] at h
  rw [show 2*duration i = duration (i+1) by unfold duration; rw [pow_succ']]
  linarith only [h,mul_le_mul_of_nonneg_left (slow_growth (A.half.trans (by norm_num)) i) A.D_pos.le]

theorem small_scale (A : Setup α) (H : ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ i : ℕ in atTop, ∃ m : ℕ, 0 < m ∧ (2:ℝ)^i ≤ L*m ∧
      H*beta m ≤ amplitude α i := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt H (one_lt_rpow (by norm_num : (1:ℝ)<2) A.alpha)
  refine ⟨(2:ℝ)^k,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop k] with i hi
  refine ⟨duration (i-k),duration_pos _,?_,?_⟩
  · rw [cast_duration,← pow_add,Nat.add_sub_of_le hi]
  rw [coe_duration]
  apply le_trans _ (show ((2:ℝ)^α)^k*amplitude α (i-k) ≤ amplitude α i by
    simpa only [Nat.sub_add_cancel hi] using growth α (i-k) k)
  exact mul_le_mul hk.le (beta_le_amplitude _ _) (beta_pos _).le (by positivity)

end Setup
end Dyad

end
end KPZ.PressureBlocks
