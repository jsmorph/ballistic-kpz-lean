module

public import KPZ.Calibration.Kernel
public import KPZ.Calibration.Range

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Calibration

private theorem smaller_power {R r p b : ℝ} (hR : 0 < R) (hr : r < p) (hb : 0 < b) :
    ∀ᶠ t : ℝ≥0 in atTop, (R*t)^r ≤ b * (t : ℝ)^p := by
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hr)).comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  filter_upwards [ht.eventually_ge_atTop (R^r / b),eventually_gt_atTop 0] with t h ht'
  have hp := NNReal.coe_pos.mpr ht'
  simp only [Function.comp_apply,id_eq,rpow_sub hp] at h
  rw [mul_rpow hR.le hp.le]
  exact (div_le_div_iff₀ hb (rpow_pos_of_pos hp r)).mp h |>.trans_eq (mul_comm _ _)

theorem kernel_scale {R r δ c : ℝ} (hR : 0 < R) (hc : 0 < c) (hr : 0 < r)
    (hrδ : r < δ) (hr' : r < 1/2) :
    ∀ᶠ t : ℝ≥0 in atTop, ∀ J : ℝ, 0 ≤ J → J ≤ R*t →
      J^r ≤ (t : ℝ)^δ ∧ J^r ≤ t ∧ J^r * beta t ≤ c*t := by
  have hv := speed_pos
  filter_upwards [eventually_ge_atTop 1,smaller_power hR hrδ one_pos,
    smaller_power hR (by linarith : r < 1) one_pos,
    smaller_power hR hr' (div_pos hc hv)] with t ht h₁ h₂ h₃
  intro J hJ hJ'
  simp only [one_mul,rpow_one] at h₁ h₂
  rw [← sqrt_eq_rpow] at h₃
  have hu := rpow_le_rpow hJ hJ' hr.le
  refine ⟨hu.trans h₁,hu.trans h₂,?_⟩
  apply le_trans (mul_le_mul (hu.trans h₃) (beta_upper ht) (beta_pos t).le (by positivity))
  rw [mul_mul_mul_comm,div_mul_cancel₀ _ hv.ne',mul_self_sqrt t.coe_nonneg]

theorem cell_power_bounds {C D N J p r : ℝ} (hC : 0 < C) (hp : 0 < p)
    (hr : 0 < r) (hr' : r * (p+3) ≤ 1) (hD : 1+C*4^p ≤ D) (hN : 1 ≤ N) (hJ : 0 ≤ J)
    (hu : 4*D*(N+1) < J^r) :
    1 ≤ J^r ∧ 4*J^r ≤ J ∧ 2*N*(J^r + C*(4*J^r)^p) ≤ J-1 := by
  let u := J^r
  have hD' : 1 ≤ D := (le_add_of_nonneg_right (by positivity)).trans hD
  have hDN := mul_le_mul_of_nonneg_right hD' (show 0 ≤ N+1 by linarith)
  have hu₁ : 4*D ≤ u := by unfold u; nlinarith
  have hu₂ : N ≤ u := by unfold u; linarith
  have hu₃ : 1 ≤ u := by linarith
  have hu₄ : 0 < u := zero_lt_one.trans_le hu₃
  have hJ' : 1 ≤ J := (rpow_le_rpow_iff zero_le_one hJ hr).mp (by rw [one_rpow]; exact hu₃)
  have h₁ : u^(p+3) ≤ J := by
    unfold u
    rw [← rpow_mul hJ]
    exact rpow_le_self_of_one_le hJ' hr'
  have h₂ : 4*u ≤ J := by
    have hh : u^2 ≤ J := by
      rw [← rpow_two]
      exact (rpow_le_rpow_of_exponent_le hu₃ (by linarith : (2 : ℝ) ≤ p+3)).trans h₁
    nlinarith
  have h₃ : u + C*(4*u)^p ≤ D * u^(p+1) := by
    rw [mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hu₄.le,rpow_add hu₄,rpow_one]
    apply le_trans _ (mul_le_mul_of_nonneg_right hD (by positivity))
    rw [add_mul,one_mul,← mul_assoc C]
    exact add_le_add (le_mul_of_one_le_left hu₄.le (one_le_rpow hu₃ hp.le))
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hu₃) (by positivity))
  refine ⟨hu₃,h₂,?_⟩
  calc
    _ ≤ 2*u*(D * u^(p+1)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hu₂ (by norm_num)) h₃ (by positivity) (by positivity)
    _ = 2*D * u^(p+2) := by rw [show p+2 = p+1+1 by ring,rpow_add hu₄ (p+1) 1,rpow_one]; ring
    _ ≤ u/2 * u^(p+2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = u^(p+3)/2 := by rw [show p+3 = p+2+1 by ring,rpow_add hu₄ (p+2) 1,rpow_one]; ring
    _ ≤ J-1 := by linarith

theorem cost_lower {t : ℝ≥0} (ht : 0 < t) {z a : ℝ} (hz : |z| ≤ 1)
    (ha : 1 < a) (hd : a * spatialWidth t ≤ |z| * t) :
    a * beta t ≤ t * loss z := by
  have hp := NNReal.coe_pos.mpr ht
  have hw := angularWidth_pos ht
  have h₁ : a * angularWidth t ≤ |z| := by
    apply le_of_mul_le_mul_right _ hp
    rw [mul_assoc,mul_comm (angularWidth t)]
    exact hd
  have h₂ : angularWidth t < |z| := (lt_mul_of_one_lt_left hw ha).trans_le h₁
  have h₃ : beta t / (t : ℝ) ≤ loss 1 :=
    le_of_not_gt fun h' => (h₂.trans_le hz).ne (width_one h'.le)
  have h₄ := (div_le_div_iff₀ hw (hw.trans h₂)).mp (loss_secant hw h₂.le hz)
  have h₅ := mul_le_mul_of_nonneg_left h₁
    (loss_nonneg (by rw [abs_of_pos hw]; exact angularWidth_le_one ht))
  have he : loss |z| = loss z := by
    rcases le_total 0 z with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,loss_even]
  rw [← angularWidth_loss ht h₃,← he,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (le_of_mul_le_mul_right
    (by linarith : a * loss (angularWidth t) * angularWidth t ≤ loss |z| * angularWidth t) hw) hp.le

theorem cell_separation {n N : ℝ≥0} (hn : 0 < n) (hN : 1 ≤ N)
    {x y j : ℤ} (hx : x ∈ cell (cellSize n) 0) (hy : y ∈ cell (cellSize n) j)
    {a : ℝ} (ha : 0 ≤ a) (hj : N*a ≤ |(j : ℝ)| - 1) :
    |(j : ℝ)| - 1 ≤ |(y : ℝ)-x| ∧ a * spatialWidth (N*n) ≤ |(y : ℝ)-x| := by
  have hm := cellSize_pos hn
  have hd := (le_div_iff₀ (by positivity : (0 : ℝ) < cellSize n)).mp (cell_displacement hm hx hy)
  have hN' := le_mul_of_one_le_left hn.le hN
  have hw : spatialWidth (N*n) ≤ N*(cellSize n : ℝ) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (Nat.le_ceil (spatialWidth n)) N.coe_nonneg)
    rw [spatialWidth,spatialWidth,NNReal.coe_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (angularWidth_antitone hn hN') n.coe_nonneg) N.coe_nonneg
  refine ⟨(le_mul_of_one_le_right ((mul_nonneg N.coe_nonneg ha).trans hj)
    (show (1 : ℝ) ≤ cellSize n by exact_mod_cast hm)).trans hd,?_⟩
  apply le_trans (mul_le_mul_of_nonneg_left hw ha)
  rw [← mul_assoc,mul_comm a]
  exact (mul_le_mul_of_nonneg_right hj (by positivity)).trans hd

theorem kernel_distant_cost {n N : ℝ≥0} (hn : 0 < n) (hN : 1 ≤ N)
    {R q c C p u : ℝ} (hR : 1 ≤ R) (hq : q < 1) (hC : 0 < C) (hp : 0 < p) (hu : 1 ≤ u)
    (hc : u * beta (N*n) ≤ c*(N*n : ℝ≥0)) {ω : Slice} (hK : KernelBounds (N*n) R q c C p u ω)
    {x y : ℤ} (hx : x ∈ cell (cellSize n) 0) (hy : |(y : ℝ)| ≤ R*(N*n : ℝ≥0))
    (hd : 2*(u + C*(4*u)^p) * spatialWidth (N*n) ≤ |(y : ℝ)-x|)
    {k : ℕ} (hk : passageScore x y ω = ↑k) :
    u ≤ (speed * (N*n : ℝ≥0) - (k : ℝ)) / beta n := by
  let t := N*n
  have hnt := le_mul_of_one_le_left hn.le hN
  have ht : 0 < t := hn.trans_le hnt
  have ht' := NNReal.coe_pos.mpr ht
  have hu' := zero_lt_one.trans_le hu
  obtain ⟨hx₀,hx'⟩ := cellSize_mem hx
  have hx₁ : |(x : ℝ)| ≤ spatialWidth t := by
    rw [abs_of_nonneg hx₀]
    exact hx'.le.trans (spatialWidth_mono hn hnt)
  have hx₂ := hx₁.trans ((spatialWidth_le t).trans (le_mul_of_one_le_left ht'.le hR))
  obtain ⟨hclose,hfar⟩ := hK x y hx₂ hy
  rw [le_div_iff₀ (beta_pos n)]
  apply le_trans (mul_le_mul_of_nonneg_left (beta_mono hn hnt) hu'.le)
  let z := ((y : ℝ)-x)/t
  rcases le_or_gt |z| q with hz|hz
  · obtain ⟨k',hk',he⟩ := hclose hz
    have he' : k' = k := WithBot.coe_eq_coe.mp (hk'.symm.trans hk)
    subst k'
    have ha : 1 < 2*(u + C*(4*u)^p) := by linarith [show 0 < C*(4*u)^p by positivity]
    have h₁ := cost_lower ht (hz.trans hq.le) ha (by
      unfold z
      rw [abs_div,abs_of_pos ht',div_mul_cancel₀ _ ht'.ne']
      exact hd)
    have hW := spatialWidth_pos ht
    have h₀ : 1 ≤ 2 + |(x : ℝ)| / spatialWidth t := by
      linarith [div_nonneg (abs_nonneg (x : ℝ)) hW.le]
    have h₂ : u + log (2 + |(x : ℝ)| / spatialWidth t) ≤ 4*u := by
      have h₂ := log_le_self (zero_le_one.trans h₀)
      linarith [(div_le_one hW).mpr hx₁]
    have h₃ := mul_le_mul_of_nonneg_left
      (rpow_le_rpow (add_nonneg hu'.le (log_nonneg h₀)) h₂ hp.le)
      (mul_nonneg hC.le (beta_pos t).le)
    change |speed*t - (k : ℝ) - t*loss z| ≤
        t*loss z / 2 + C * beta t * (u + log (2 + |(x : ℝ)| / spatialWidth t))^p at he
    change u * beta t ≤ speed*t - (k : ℝ)
    linarith [(abs_le.mp he).1]
  · exact hc.trans (hfar hz k hk)

end Calibration

end
end KPZ
