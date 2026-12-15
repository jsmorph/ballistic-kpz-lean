module

public import KPZ.Response.PanelPowers
public import KPZ.Centered.Theorem

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Cylinder

open Exposure
open scoped ENNReal

open Calibration Fields Diameter
open Ramp (Prices)

variable {n L R : ℕ} {S t : ℝ≥0} {D p X d : ℝ}

def gridConstant (p : ℝ) (L : ℕ) := 45 + 4*√(45*(4*(L:ℝ)+1))/p

theorem grid_error (ht : 0 < t) (hp : 0 < p) (hn : 0 < n) (hx : 1 ≤ X)
    (h : (2*((R:ℝ)/cellSize t)+5)*X^6 ≤ 45*n) (L : ℕ) (z : ℤ) :
    Ramp.gridError t p z n R L ≤ gridConstant p L / X^3 := by
  have hx' := zero_lt_one.trans_le hx
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [Ramp.gridError,gridConstant,add_div]
  apply add_le_add
  · have h₁ : (Ramp.grid t z R).card * X^3 ≤ 45*(n:ℝ) :=
      (mul_le_mul (Ramp.grid_card ht z R) (pow_le_pow_right₀ hx (by decide : 3 ≤ 6))
        (by positivity) (by positivity)).trans h
    have h₂ := exp_neg_le hn' 1
    rw [Nat.factorial_one,Nat.cast_one,pow_one] at h₂
    apply (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _)).trans
    rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
    exact h₁
  rw [div_le_div_iff₀ (by positivity) (by positivity),div_mul_eq_mul_div,
    le_div_iff₀ hp]
  have he := root_bound hx' (by positivity) (by positivity : 0 ≤ 4*(L:ℝ)+1) h
  linarith only [mul_le_mul_of_nonneg_left he hp.le]

theorem tests_narrow (hd : 0 < d) (L : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ ⦃t S : ℝ≥0⦄, 1 ≤ t → S = n*t →
      (((L+1)*cellSize t : ℕ):ℝ) ≤ d*spatialWidth S := by
  obtain ⟨c,η,hc,hη,hg⟩ := beta_growth
  have ht := (tendsto_rpow_atTop hη).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1,ht.eventually_ge_atTop (10*((L:ℝ)+1)/(c*d))]
    with n hn h t S ht hS
  have h₀ := zero_lt_one.trans_le ht
  have h₁ := NNReal.coe_pos.mpr h₀
  have hs : t ≤ S := hS.symm ▸ le_mul_of_one_le_left t.coe_nonneg (by exact_mod_cast hn)
  have he := hg t S ht hs
  rw [show (S:ℝ)/t = n by rw [hS,NNReal.coe_mul,NNReal.coe_natCast,
    mul_div_cancel_right₀ _ h₁.ne'],le_div_iff₀ (beta_pos _)] at he
  have hw := (div_le_div_iff₀ (spatialWidth_pos (h₀.trans_le hs)) (beta_pos _)).mp
    (spatialWidth_ratio h₀ hs).2
  have hc' : c*(n:ℝ)^η * spatialWidth t ≤ spatialWidth S := by
    apply le_of_mul_le_mul_left _ (beta_pos t)
    linarith only [hw,mul_le_mul_of_nonneg_right he (spatialWidth_pos h₀).le]
  have hh : 10*((L:ℝ)+1) ≤ (n:ℝ)^η * (c*d) := (div_le_iff₀ (by positivity)).mp h
  have hm : (cellSize t:ℝ) ≤ 10*spatialWidth t := by simpa [shell] using shell_size ht 0
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  apply (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (L:ℝ)+1)).trans
  linarith only [mul_le_mul_of_nonneg_right hh (spatialWidth_pos h₀).le,
    mul_le_mul_of_nonneg_left hc' hd.le]

theorem panel_sizes {ε : ℝ} (hd : 0 < d) (hD : 1 ≤ D) (hp : 0 < p) (he : 0 < ε)
    (L : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ t : ℝ≥0 in atTop, ∀ S : ℝ≥0, S = n*t →
      D*beta S ≤ n*beta t ∧ ∀ R : ℕ, d*spatialWidth S ≤ R → R ≤ 2*span D S →
        (L+1)*cellSize t ≤ R ∧ ∀ z, Ramp.gridError t p z n R L ≤ ε := by
  obtain ⟨γ,hγ,hγ',hg⟩ := scale_gain angular_contraction
  let X := max 4 (max D (gridConstant p L / ε))
  have hX : 4 ≤ X := le_max_left _ _
  have hX' : 1 ≤ X := by linarith only [hX]
  have h₁ : D ≤ X := le_trans (le_max_left _ _) (le_max_right _ _)
  have h₂ : gridConstant p L / X^3 ≤ ε := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact (div_le_iff₀ he).mp ((le_trans (le_max_right _ _) (le_max_right _ _) :
      gridConstant p L / ε ≤ X).trans (le_self_pow₀ hX' (by decide)))
  have hi := (tendsto_rpow_atTop hγ).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hi.eventually_ge_atTop (X^8),eventually_gt_atTop 0,tests_narrow hd L]
    with n hn hn' hw
  filter_upwards [hg,eventually_ge_atTop 1] with t ht ht' S hS
  have htS : t ≤ S := hS.symm ▸ le_mul_of_one_le_left t.coe_nonneg (by exact_mod_cast hn')
  have h := ht S htS
  rw [show (S:ℝ)/t = n by rw [hS,NNReal.coe_mul,NNReal.coe_natCast,
    mul_div_cancel_right₀ _ (NNReal.coe_pos.mpr (zero_lt_one.trans_le ht')).ne']] at h
  obtain ⟨hb,hg⟩ := size_bound ht' htS hD hX h₁ hn hγ' hn' h.1 h.2
  refine ⟨hb,fun R hr hR => ⟨Nat.cast_le.mp ((hw ht' hS).trans hr),fun z => ?_⟩⟩
  apply le_trans _ h₂
  apply grid_error (zero_lt_one.trans_le ht') hp hn' hX'
  refine le_trans ?_ hg
  gcongr

end Cylinder

end Coordinates

end Response

end
end KPZ
