module

public import KPZ.PressureBlocks.Offers
public import KPZ.Calibration.Width

@[expose] public section

namespace KPZ.PressureBlocks

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields Real

/-- First failure for the bound at price A⋅s^α on the central fraction ρ of the width. -/
structure Failure (α ρ : ℝ) where
  K : ℝ
  A : ℝ
  m : ℕ
  x : ℤ
  alpha : 0 < α
  alpha_le : α ≤ 1
  rho : 0 < ρ
  rho_le : ρ ≤ 1/2
  hK : 1 ≤ K
  hA : K ≤ A
  hm : 0 < m
  scale : K * beta m ≤ A * (m : ℝ)^α
  earlier : ∀ s : ℕ, 0 < s → s < m → ∀ y : ℤ,
    |(y : ℝ)| ≤ ρ*s*width (A*(s : ℝ)^α/s) → B s y ≤ A*(s : ℝ)^α
  central : |(x : ℝ)| ≤ ρ*m*width (A*(m : ℝ)^α/m)
  fail : A*(m : ℝ)^α < B m x

namespace Failure

def large (α ρ : ℝ) := Filter.comap (Failure.K (α := α) (ρ := ρ)) atTop

variable {α ρ : ℝ} (F : Failure α ρ)

def t : ℝ := F.m
def a : ℝ := F.A * F.t^α
def v : ℝ := width (F.a / F.t)
def W : ℝ := F.t * F.v

theorem K_pos : 0 < F.K := zero_lt_one.trans_le F.hK
theorem A_pos : 0 < F.A := F.K_pos.trans_le F.hA
theorem t_one : 1 ≤ F.t := by unfold t; exact_mod_cast (show 1 ≤ F.m from F.hm)
theorem t_pos : 0 < F.t := zero_lt_one.trans_le F.t_one
theorem a_pos : 0 < F.a := mul_pos F.A_pos (Real.rpow_pos_of_pos F.t_pos _)
theorem bad : F.a < B F.m F.x := F.fail
theorem beta_le : F.K*beta F.m ≤ F.a := F.scale
theorem a_le : F.a < speed*F.t := F.fail.trans_le (B_upper _ _)
theorem price_pos : 0 < F.a / F.t := div_pos F.a_pos F.t_pos
theorem v_pos : 0 < F.v := width_pos F.price_pos
theorem v_le : F.v ≤ 1 := (width_mem F.price_pos.le).2
theorem W_pos : 0 < F.W := mul_pos F.t_pos F.v_pos
theorem W_le : F.W ≤ F.t := mul_le_of_le_one_right F.t_pos.le F.v_le
theorem x_le : |(F.x : ℝ)| ≤ ρ*F.W := by
  rw [W,← mul_assoc]
  exact F.central

theorem W_ge : F.a/speed ≤ F.W := by
  have h : F.a/F.t/speed ≤ 1 := by
    rw [div_le_iff₀ speed_pos,one_mul,div_le_iff₀ F.t_pos]
    exact F.a_le.le
  have h' : F.a/F.t/speed ≤ F.v := by
    apply le_width ⟨(div_pos F.price_pos speed_pos).le,h⟩
    have he : |F.a/F.t/speed| = F.a/F.t/speed := abs_of_pos (div_pos F.price_pos speed_pos)
    apply (loss_linear (he.le.trans h)).trans
    rw [he,mul_div_cancel₀ _ speed_pos.ne']
  rw [W,← div_le_iff₀' F.t_pos,div_right_comm]
  exact h'

theorem tendsto_K : Tendsto Failure.K (large α ρ) atTop := tendsto_comap

theorem tendsto_a : Tendsto Failure.a (large α ρ) atTop := by
  apply tendsto_atTop_mono _ tendsto_K
  exact fun F => (le_mul_of_one_le_right F.K_pos.le (beta_one_le _)).trans F.scale

theorem tendsto_t : Tendsto Failure.t (large α ρ) atTop := by
  apply tendsto_atTop_mono _ (tendsto_a.atTop_div_const speed_pos)
  exact fun F => (div_le_iff₀' speed_pos).mpr F.a_le.le

theorem tendsto_m : Tendsto Failure.m (large α ρ) atTop :=
  (tendsto_natCast_atTop_iff (R := ℝ)).mp tendsto_t

theorem tendsto_W : Tendsto Failure.W (large α ρ) atTop :=
  tendsto_atTop_mono Failure.W_ge (tendsto_a.atTop_div_const speed_pos)

theorem shape_le : shapeCost F.m 0 F.x ≤ ρ*F.a := by
  have hx : |(F.x : ℝ)/F.t| ≤ ρ*F.v := by
    rw [abs_div,abs_of_pos F.t_pos,div_le_iff₀ F.t_pos,mul_right_comm, mul_assoc]
    exact F.x_le
  have hv : ρ*F.v ≤ 1 := by
    apply (mul_le_of_le_one_right F.rho.le F.v_le).trans
    exact F.rho_le.trans (by norm_num)
  have hl := loss_mono ⟨abs_nonneg _,hx.trans hv⟩ ⟨(mul_pos F.rho F.v_pos).le,hv⟩ hx
  rw [loss_abs] at hl
  have hc : loss (ρ*F.v) ≤ ρ*loss F.v := by
    have h := loss_convex.2
      (show F.v ∈ Set.Icc (-1 : ℝ) 1 from ⟨by linarith [F.v_pos],F.v_le⟩)
      (show (0:ℝ) ∈ Set.Icc (-1 : ℝ) 1 by norm_num) F.rho.le
      (show 0 ≤ 1-ρ by linarith [F.rho_le]) (by ring)
    simpa [loss_zero] using h
  have hv' : loss F.v ≤ F.a/F.t := loss_width_le F.price_pos.le
  rw [shapeCost,Int.cast_zero,sub_zero,NNReal.coe_natCast]
  change F.t * loss ((F.x:ℝ)/F.t) ≤ _
  apply (mul_le_mul_of_nonneg_left (hl.trans (hc.trans
    (mul_le_mul_of_nonneg_left hv' F.rho.le))) F.t_pos.le).trans
  rw [mul_left_comm,mul_div_cancel₀ _ F.t_pos.ne']

theorem price_small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ F in large α ρ, F.a < ε*F.t := by
  have ht : Tendsto (fun F => (F.m:ℝ≥0)) (large α ρ) atTop :=
    tendsto_natCast_atTop_iff.mpr tendsto_m
  filter_upwards [ht.eventually (mean_shape_upper (show (1:ℝ)/2 < 1 by norm_num)
    (half_pos hε))] with F h
  have hx := F.x_le.trans ((mul_le_mul_of_nonneg_left F.W_le F.rho.le).trans
    (mul_le_mul_of_nonneg_right F.rho_le F.t_pos.le))
  have hh : B F.m F.x ≤ shapeCost F.m 0 F.x + ε/2*F.t := h _ hx
  linarith only [F.bad,hh,F.shape_le,mul_le_mul_of_nonneg_right F.rho_le F.a_pos.le]


theorem width_le {s : ℕ} (hs : 0 < s) (hs' : s ≤ F.m) :
    F.v ≤ width (F.A * (s:ℝ)^α/s) := by
  apply width_mono F.price_pos.le (Set.mem_Ici.mpr (by have := F.A_pos; positivity))
  have h : (s : ℝ) ≤ F.t := by unfold t; exact_mod_cast hs'
  have hp : 0 < (s : ℝ) := by positivity
  have hh := rpow_le_rpow_of_nonpos hp h (sub_nonpos.mpr F.alpha_le)
  rw [rpow_sub hp,rpow_sub F.t_pos,rpow_one,rpow_one] at hh
  rw [a,mul_div_assoc,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hh F.A_pos.le

theorem connector {δ ε ψ : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hψ : 0 < ψ)
    (hψ' : ψ^α ≤ ε/4) :
    ∀ᶠ F in large α ρ, ∀ s : ℕ, δ*F.t ≤ s → (s : ℝ) ≤ ψ*F.t → s < F.m →
      ∀ x y : ℤ, |(y : ℝ)-x| ≤ ρ*δ*F.W →
      1/2 ≤ (clocks s).real (offer s x y (ε*F.a)) := by
  have he := exp_pos 1
  have hv := speed_pos
  filter_upwards [price_small (show 0 < speed*δ/ε by positivity),
    tendsto_K.eventually_ge_atTop (exp 1/(ε/4))] with F ha hk s hd hs hs' x y hxy
  have hp := (mul_pos hδ F.t_pos).trans_le hd
  have hn : 0 < s := by exact_mod_cast hp
  have hs0 : 0 < (s:ℝ≥0) := by exact_mod_cast hn
  apply offer_half hs0 (mul_pos hε F.a_pos)
  · have h : ε*F.a ≤ speed*(δ*F.t) := by
      rw [← mul_assoc,← le_div_iff₀' hε,← div_mul_eq_mul_div]
      exact ha.le
    exact h.trans (mul_le_mul_of_nonneg_left hd hv.le)
  have hy : |((y-x:ℤ):ℝ)| ≤ ρ*s*width (F.A*(s:ℝ)^α/s) := by
    rw [Int.cast_sub]
    apply hxy.trans
    rw [W,← mul_assoc,mul_assoc ρ]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hd F.rho.le) (F.width_le hn hs'.le)
      F.v_pos.le (mul_pos F.rho hp).le
  have hB : B s (y-x) ≤ ε/4*F.a := by
    apply (F.earlier _ hn hs' _ hy).trans
    have hh := Real.rpow_le_rpow hp.le hs F.alpha.le
    rw [Real.mul_rpow hψ.le F.t_pos.le] at hh
    rw [a,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_right hψ'
      (rpow_pos_of_pos F.t_pos _).le)) F.A_pos.le
  have hβ : beta s * exp 1 ≤ ε/4*F.a := by
    apply le_trans _ (mul_le_mul_of_nonneg_left F.beta_le (by positivity))
    rw [← mul_assoc,mul_comm (beta s)]
    exact mul_le_mul ((div_le_iff₀' (by positivity : 0 < ε/4)).mp hk)
      (beta_mono hs0 (by exact_mod_cast hs'.le)) (beta_pos _).le
      (mul_pos (by positivity) F.K_pos).le
  linarith

theorem vertical {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ F in large α ρ, ∀ s : ℕ, δ*F.t ≤ s → s < F.m → ∀ x : ℤ,
      1/2 ≤ (clocks s).real (offer s x x (4*F.a)) := by
  filter_upwards [connector (ρ := ρ) hδ (by norm_num : (0:ℝ) < 4)
    zero_lt_one (by simp : (1:ℝ)^α ≤ 4/4)] with F h s hd hs x
  apply h s hd (by rw [one_mul,t]; exact_mod_cast hs.le) hs
  rw [sub_self,abs_zero]
  exact (mul_pos (mul_pos F.rho hδ) F.W_pos).le

theorem small_fraction {ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/100 ∧ (8*δ)^α ≤ ε/4 := by
  let δ := min (1/100) ((ε/4)^α⁻¹/8)
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hd,min_le_left _ _,?_⟩
  have h := (le_div_iff₀' (show (0:ℝ) < 8 by norm_num)).mp
    (show δ ≤ (ε/4)^α⁻¹/8 from min_le_right _ _)
  have he := Real.rpow_le_rpow (by positivity) h hα.le
  rwa [Real.rpow_inv_rpow (by positivity) hα.ne'] at he

end Failure

end
end KPZ.PressureBlocks
