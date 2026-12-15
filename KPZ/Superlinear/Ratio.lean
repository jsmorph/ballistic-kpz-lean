module

public import KPZ.Fields.LossGap
public import KPZ.PressureBlocks.Sublinear

@[expose] public section

namespace KPZ.Superlinear

open MeasureTheory Filter Topology Real
open Fields Calibration Fields.Contact PressureBlocks PressureBlocks.Dyad
open scoped NNReal ENNReal
noncomputable section

variable {α p q x y ε K : ℝ} {i j : ℕ}

def slope (p : ℝ) := p / width p

theorem slope_pos (hp : 0 < p) : 0 < slope p := div_pos hp (width_pos hp)

theorem slope_mono (hp : 0 < p) (hpq : p ≤ q) : slope p ≤ slope q := by
  have hq := hp.trans_le hpq
  rw [slope,slope,div_le_div_iff₀ (width_pos hp) (width_pos hq),mul_comm p,mul_comm q]
  exact (div_le_div_iff₀ hq hp).mp (width_ratio hp hpq)

theorem slope_tilt (hp : 0 < p) : tiltSpeed (slope p) ≤ speed + p := by
  simpa only [div_one,one_mul,slope] using tilt_width hp one_pos

theorem width_loss (hp : 0 < loss x) (hx : 0 < x) (hx' : x ≤ 1) : width (loss x) = x := by
  have hw := le_width (b := loss x) ⟨hx.le,hx'⟩ le_rfl
  refine le_antisymm ?_ hw
  apply le_of_mul_le_mul_right _ hp
  have hl := loss_scaled hx.le hw (width_mem hp.le).2
  exact hl.trans (mul_le_mul_of_nonneg_left (loss_width_le hp.le) hx.le)

theorem slope_power (hl : ∀ u : ℝ, 0 < u → u ≤ 1 → 0 < loss u) {c : ℝ} (hK : 1 < K) (hc : 1 < c)
    (h : ∀ p : ℝ, 0 < p → K*p ≤ loss 1 → c*slope p ≤ slope (K*p)) :
    SuperlinearLoss := by
  have hK' := zero_lt_one.trans hK
  have hc' := zero_lt_one.trans hc
  have ht : ContinuousAt (fun t : ℝ => K^t) 0 := by fun_prop (disch := positivity)
  obtain ⟨η,hη,hc₀⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from eventually_mem_nhdsWithin).and
    ((ht.tendsto.eventually (gt_mem_nhds (by simpa : K^(0:ℝ) < c))).filter_mono
      nhdsWithin_le_nhds)).exists
  change K^η < c at hc₀
  have step (p : ℝ) (hp : 0 < p) (n : ℕ) (hn : K^n * p ≤ loss 1) :
      c^n * slope p ≤ slope (K^n * p) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_assoc] at hn
      have hh : K^n*p ≤ loss 1 := (le_mul_of_one_le_left (by positivity) hK.le).trans hn
      rw [pow_succ',mul_assoc,pow_succ' K,mul_assoc]
      exact (mul_le_mul_of_nonneg_left (ih hh) hc'.le).trans (h _ (by positivity) hn)
  refine ⟨1/c,η,by positivity,hη,?_⟩
  intro x y hx hxy hy
  have hp := hl x hx (hxy.trans hy)
  have hy' := hx.trans_le hxy
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near ((one_le_div hx).mpr hxy) hK
  have ht : K^n * loss x ≤ loss y := by
    apply le_of_mul_le_mul_left _ hx
    have hm := (le_div_iff₀ hx).mp hn
    rw [mul_left_comm,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hm hp.le).trans (loss_scaled hx.le hxy hy)
  have h₁ := (step _ hp n (ht.trans (loss_increase hy'.le hy le_rfl))).trans
    (slope_mono (by positivity) ht)
  rw [slope,slope,width_loss hp hx (hxy.trans hy),width_loss (hl _ hy' hy) hy' hy] at h₁
  have h₂ : 1/c*(y/x)^η ≤ c^n := by
    rw [one_div,inv_mul_le_iff₀ hc',← pow_succ']
    apply (rpow_le_rpow (by positivity) hn'.le hη.le).trans
    rw [← rpow_natCast_mul hK'.le,mul_comm _ η,rpow_mul_natCast hK'.le]
    exact pow_le_pow_left₀ (by positivity) hc₀.le _
  rw [rpow_add (by positivity),rpow_one]
  calc
    _ = 1/c*(y/x)^η * (loss x / x) * y := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right h₂ (by positivity)).trans h₁) hy'.le).trans_eq
        (div_mul_cancel₀ _ hy'.ne')

end
end KPZ.Superlinear
