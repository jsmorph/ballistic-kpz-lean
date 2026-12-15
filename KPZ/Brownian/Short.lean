module

public import KPZ.Brownian.Windows
public import KPZ.Response.StepScales

@[expose] public section

namespace KPZ.Brownian

open MeasureTheory ProbabilityTheory Filter Topology Real
open Profiles
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields Equilibrium Response

variable {ρ : ProbabilityMeasure Profile} {t : ℝ≥0} {ζ : ℝ} {n : ℕ}

theorem short_increment (hρ : StationarySlopes ρ) :
    ∃ K p : ℝ, 0 < K ∧ 0 < p ∧ ∀ n : ℕ, 1 ≤ n → ∀ ℓ : ℕ, 1 ≤ ℓ →
      (ℓ:ℝ) ≤ spatialWidth n → ∀ j k : ℤ, (k-j).natAbs ≤ ℓ →
        NormBound (stationaryLaw ρ) (Response.increment j k) 2
          (K*beta n*((ℓ:ℝ)/spatialWidth n)^p) := by
  obtain ⟨B,hB,h⟩ := stationary_window hρ
  obtain ⟨c,p,hc,hp,hb⟩ := beta_growth
  refine ⟨B/c,p,by positivity,hp,?_⟩
  intro n hn ℓ hℓ hℓ' j k hj
  have hn' : 1 ≤ (n:ℝ≥0) := by exact_mod_cast hn
  obtain ⟨r,hr,hrn,he⟩ := Mixing.width_time (by exact_mod_cast hℓ) hn' hℓ'
  rw [increment_eq]
  apply Response.NormBound.comp _ (stationaryLaw_translate hρ j)
  have hm := (h r hr ℓ he.ge).down (by norm_num : (2:ℝ≥0∞) ≤ 4)
  have hh : NormBound (stationaryLaw ρ) (walk (k-j)) 2 (B*beta r) :=
    hm.mono_ae (measurable_walk _).aestronglyMeasurable
      (ae_of_all _ fun y => (le_windowSup walk (mem_window.mpr (by simpa using hj)) y).trans
        (le_abs_self _))
  apply hh.mono
  have hw := width_pos_nat hn
  have hb' := hb r n hr hrn
  have hbr := beta_pos r
  have hbn := beta_pos n
  have hr' := NNReal.coe_pos.mpr (zero_lt_one.trans_le hr)
  have hn₁ : 0 < (n:ℝ) := by exact_mod_cast hn
  have hx := (spatialWidth_ratio (zero_lt_one.trans_le hr) hrn).1
  rw [he,NNReal.coe_natCast] at hx
  rw [NNReal.coe_natCast, ← inv_div, inv_rpow (by positivity)] at hb'
  calc
    _ ≤ B/c*beta n*((r:ℝ)/n)^p := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hbr] at hb'
      rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hc]
      linarith only [mul_le_mul_of_nonneg_left hb' hB.le]
    _ ≤ _ := by gcongr

theorem gap_control (hρ : StationarySlopes ρ) {a : ℝ} (ha : 0 < a) :
    ∃ K e : ℝ, 0 < K ∧ 0 < e ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℝ≥0, (n:ℝ≥0) ≤ t → t ≤ 2*n →
      ∀ j k : ℤ, (k-j).natAbs ≤ ⌈(t:ℝ)^(-a)*spatialWidth t⌉₊ →
      NormBound (stationaryLaw ρ) (Response.increment j k) 2 (K*beta n/(n:ℝ)^e) := by
  obtain ⟨K,p,hK,hp,h⟩ := short_increment hρ
  obtain ⟨σ,hσ,hs⟩ := width_power beta_growth
  let d := min (a/4) (σ/4)
  have hd : 0 < d := by unfold d; positivity
  have ha' : 4*d ≤ a := by linarith [show d ≤ a/4 from min_le_left _ _]
  have hs' : 4*d ≤ σ := by linarith [show d ≤ σ/4 from min_le_right _ _]
  refine ⟨K,d*p,hK,mul_pos hd hp,?_⟩
  have ht := (tendsto_rpow_atTop hd).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hs,eventually_ge_atTop 1,ht.eventually_ge_atTop 3]
    with n hσ hn hd' t ht ht' j k hj
  have hn₀ : (0:ℝ) < n := by exact_mod_cast hn
  have ht₀ := (show (0:ℝ≥0) < n by exact_mod_cast hn).trans_le ht
  have hw := width_pos_nat hn
  let ℓ := ⌈(t:ℝ)^(-a)*spatialWidth t⌉₊
  have hℓ : 1 ≤ ℓ := Nat.ceil_pos.mpr
    (mul_pos (rpow_pos_of_pos (NNReal.coe_pos.mpr ht₀) _) (spatialWidth_pos ht₀))
  change 3 ≤ (n:ℝ)^d at hd'
  have h₂ : (ℓ:ℝ) ≤ spatialWidth n/(n:ℝ)^d := by
    apply (gap_radius hn ht ht' hd ha' hs' hσ).trans
    have hl : 3 ≤ ((n:ℝ)^d)^3 := hd'.trans
      (le_self_pow₀ (by linarith) (by decide))
    rw [div_le_div_iff₀ (by positivity) (by positivity),show 4=3+1 by rfl,pow_succ]
    linarith only [mul_le_mul_of_nonneg_right hl (show 0 ≤ spatialWidth n * (n:ℝ)^d by positivity)]
  have h₃ := h₂.trans (div_le_self hw.le (by linarith))
  apply (h n hn _ hℓ h₃ j k hj).mono
  rw [rpow_mul hn₀.le,div_eq_mul_inv (K*beta n),← inv_rpow (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (mul_pos hK (beta_pos n)).le
  apply rpow_le_rpow (by positivity) _ hp.le
  rw [div_le_iff₀ hw,mul_comm,← div_eq_mul_inv]
  exact h₂

end
end KPZ.Brownian
