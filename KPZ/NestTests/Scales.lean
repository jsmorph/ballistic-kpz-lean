module

public import KPZ.NestGrid.Basic
public import KPZ.Response.AnnulusFeasible
public import KPZ.Response.ProbeGrid
public import KPZ.Fields.Scales
public import KPZ.Calibration.RegularWidth

@[expose] public section

namespace KPZ.Response.Coordinates.Nest

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Real

theorem room {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) (l₀ : ℕ) (b : ℝ) :
    ∀ᶠ n : ℝ≥0 in atTop, ∀ N : ℝ≥0, n ≤ N → ∀ l : ℕ,
    n^(1-ρ/2) ≤ (2:ℝ≥0)^l → (2:ℝ≥0)^l ≤ n^(1-ρ/4) →
    l₀ ≤ l ∧ 256*(((2:ℝ≥0)^l : ℝ≥0):ℝ) ≤ N ∧ 1 ≤ spatialWidth (2^l) ∧
    (log n)^b ≤ beta (2^l) ∧ ∀ t : ℝ, (n:ℝ)^(1-ρ/8) ≤ t → t ≤ (N:ℝ)/2 →
      64*(((2:ℝ≥0)^l : ℝ≥0):ℝ) ≤ t ∧ 64*(((2:ℝ≥0)^l : ℝ≥0):ℝ) ≤ N-t := by
  have ha : 0 < 1-ρ/2 := by linarith
  have hn := NNReal.tendsto_rpow_atTop ha
  have hh := (tendsto_rpow_atTop (by positivity : 0 < ρ/8)).comp
    (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  filter_upwards [eventually_ge_atTop 1, hn.eventually_ge_atTop (2^l₀),
    ((spatialWidth_tendsto Fields.beta_growth).comp hn).eventually_ge_atTop 1,
    Annulus.polylog_slack ha b, hh.eventually_ge_atTop 256] with n hn hl hw hx h
  intro N hN l h₁ h₂
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans_le hn'
  have hle : 256*(((2:ℝ≥0)^l : ℝ≥0):ℝ) ≤ (n:ℝ)^(1-ρ/8) := by
    have hu := NNReal.coe_le_coe.mpr h₂
    rw [NNReal.coe_rpow] at hu
    rw [show (1:ℝ)-ρ/8 = ρ/8+(1-ρ/4) by ring, rpow_add hn₀]
    exact mul_le_mul h hu (NNReal.coe_nonneg _) (by positivity)
  have hN' := hle.trans ((rpow_le_rpow_of_exponent_le hn' (by linarith : 1-ρ/8 ≤ 1)).trans
    ((rpow_one _).le.trans (NNReal.coe_le_coe.mpr hN)))
  refine ⟨(pow_le_pow_iff_right₀ (by norm_num : (1:ℝ≥0) < 2)).1 (hl.trans h₁),
    hN', le_trans hw (spatialWidth_mono (by positivity) h₁),
    hx _ (one_le_pow₀ (by norm_num)) (by simpa using NNReal.coe_le_coe.mpr h₁), ?_⟩
  intro t ht ht'
  constructor <;> linarith [NNReal.coe_nonneg ((2:ℝ≥0)^l)]

theorem gap {ξ γ : ℝ} (hξ : 0 < ξ) (hγ : 0 < γ) (H : ℝ) :
    ∃ K : ℕ, 0 < K ∧ ∀ l j : ℕ, j+K ≤ l →
      8*(((2:ℝ≥0)^j : ℝ≥0):ℝ) ≤ γ*(((2:ℝ≥0)^l : ℝ≥0):ℝ) ∧
      4*spatialWidth (2^j) ≤ spatialWidth (2^l) ∧
      20*(H*beta (2^j)) ≤ ξ*beta (2^l) := by
  obtain ⟨c,η,hc,hη,h⟩ := Fields.beta_growth
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  have hw := ((tendsto_rpow_atTop hη).comp ht).const_mul_atTop hc
  obtain ⟨K,hK,ht',hw'⟩ := ((eventually_gt_atTop 0).and
    ((ht.eventually_ge_atTop (8/γ)).and (hw.eventually_ge_atTop (max 4 (20*H/ξ))))).exists
  refine ⟨K,hK,?_⟩
  intro l j hl
  let R := (2:ℝ≥0)^l
  let r := (2:ℝ≥0)^j
  have hr : 1 ≤ r := one_le_pow₀ (by norm_num)
  have hr' := zero_lt_one.trans_le hr
  have hR : r ≤ R := pow_le_pow_right₀ (by norm_num) (by omega)
  have hratio : (2:ℝ)^K ≤ (R:ℝ)/r := by
    rw [le_div_iff₀ (NNReal.coe_pos.mpr hr')]
    simp only [R,r,NNReal.coe_pow]
    norm_num
    rw [mul_comm, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hl
  have hβ : max 4 (20*H/ξ) ≤ beta R / beta r :=
    (hw'.trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (by positivity) hratio hη.le) hc.le)).trans (h _ _ hr hR)
  refine ⟨((div_le_div_iff₀ hγ (NNReal.coe_pos.mpr hr')).1 (ht'.trans hratio)).trans_eq
    (mul_comm _ _),?_,?_⟩
  · have hw := (div_le_div_iff₀ (spatialWidth_pos (hr'.trans_le hR)) (beta_pos _)).1
      (spatialWidth_ratio hr' hR).2
    have hd := (le_div_iff₀ (beta_pos _)).1 ((le_max_left _ _).trans hβ)
    apply le_of_mul_le_mul_left _ (beta_pos r)
    change beta r * (4*spatialWidth r) ≤ beta r * spatialWidth R
    linarith only [mul_le_mul_of_nonneg_right hd (spatialWidth_pos hr').le, hw]
  have hv := (div_le_div_iff₀ hξ (beta_pos r)).1 ((le_max_right _ _).trans hβ)
  change 20*(H*beta r) ≤ ξ*beta R
  linarith only [hv]

theorem box_subset {Q γ : ℝ} {R r : ℝ≥0} {c : Center} {z w : Tile}
    (hQ : 100 ≤ Q) (hg : γ ≤ 1/1000) (ht : 8*(r:ℝ) ≤ γ*R)
    (hw : 4*spatialWidth r ≤ spatialWidth R) (hw' : 1 ≤ spatialWidth R)
    (hz : |(z.1:ℝ)-c.2| ≤ (R:ℝ)/8) (hz' : |(z.2:ℝ)-c.1| ≤ spatialWidth R)
    (hm : |(w.1:ℝ)-c.2| ≤ (r:ℝ)/8) (hm' : |(w.2:ℝ)-c.1| ≤ spatialWidth r) :
    box Q r w ⊆ box Q R z := by
  have htime := mul_le_mul_of_nonneg_right hg R.coe_nonneg
  have h₀ := abs_le.mp hz
  have h₁ := abs_le.mp hm
  intro i hi
  refine ⟨(Int.floor_mono ?_).trans hi.1, hi.2.1.trans_le (Int.ceil_mono ?_), ?_⟩
  · linarith [R.coe_nonneg]
  · linarith [R.coe_nonneg]
  have hQ' : 0 ≤ Q := by linarith
  have hwr := (abs_nonneg _).trans hm'
  have hh : |(i.2:ℝ)-w.2| ≤ Q*spatialWidth r + 1 :=
    (Ramp.window_iff.mp hi.2.2).trans (Nat.ceil_lt_add_one (mul_nonneg hQ' hwr)).le
  apply Band.mem_window_of_real
  apply le_trans _ (Nat.le_ceil _)
  rw [abs_sub_comm] at hz'
  linarith [abs_sub_le (i.2:ℝ) w.2 (z.2:ℝ), abs_sub_le (w.2:ℝ) c.1 (z.2:ℝ),
    mul_le_mul_of_nonneg_left hw hQ', mul_le_mul_of_nonneg_right hQ (zero_le_one.trans hw')]

end
end KPZ.Response.Coordinates.Nest
