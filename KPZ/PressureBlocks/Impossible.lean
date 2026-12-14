module

public import KPZ.PressureBlocks.Vertical

@[expose] public section

namespace KPZ.PressureBlocks

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Real

namespace Failure

variable {α ρ θ ε : ℝ} {F : Failure α ρ} {n : ℕ}

theorem crossing_condition (hθ : 0 < θ) (hρ : ρ*(10+mass 1+θ) ≤ 1/4)
    (hn : F.t/4 < (n:ℝ)) (hn' : n ≤ F.m) :
    (|F.x|:ℤ)*(10+mass 1+θ/F.a*n*(speed-profile F.v)) < n*F.v := by
  have hb : (n:ℝ) ≤ F.t := Nat.cast_le.mpr hn'
  have hc : θ/F.a*n*(speed-profile F.v) ≤ θ := by
    have h : speed-profile F.v ≤ F.a/F.t := loss_width_le F.price_pos.le
    have ha := F.a_pos
    have ht := F.t_pos
    apply le_trans (b := θ/F.a*F.t*(F.a/F.t))
    · exact mul_le_mul_of_nonneg_left h (by positivity) |>.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb
          (div_pos hθ ha).le) F.price_pos.le)
    apply le_of_eq
    field_simp
  have hm := mass_nonneg 1
  rw [Int.cast_abs]
  calc
    _ ≤ |(F.x:ℝ)| * (10+mass 1+θ) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    _ ≤ ρ*F.W*(10+mass 1+θ) := mul_le_mul_of_nonneg_right F.x_le (by positivity)
    _ ≤ 1/4*F.W := by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right hρ F.W_pos.le
    _ < n*F.v := by rw [W,← mul_assoc]; exact mul_lt_mul_of_pos_right (by linarith) F.v_pos

theorem horizontal (hl : 0 < loss (1/4)) (hα : 0 < α) (hρ : 0 < ρ)
    (hρ' : ρ ≤ 1/2) (hε : 0 < ε) (hθ : 0 < θ) (he : 6 ≤ θ*(ε/3))
    (hr : ρ*(10+mass 1+θ) ≤ 1/4) :
    ∀ᶠ F in large α ρ, chance 4/4 ≤ (clocks F.m).real (offer F.m 0 F.x (ε*F.a)) := by
  have hγ : 0 < ε/3 := by positivity
  filter_upwards [local_bound hα hρ hθ,tilt_small θ,
    moment_bound hα hρ hθ (ε/3) (by positivity : 0 < exp (-4)/4),
    vertical_half hl hα hρ hρ' hγ,vertical_half hl hα hρ hρ' hε,tendsto_m.eventually_ge_atTop 16]
    with F hloc htilt hm hv hv' ht
  by_cases hx : F.x = 0
  · rw [hx]
    have hh : 1/8*F.t ≤ (F.m:ℝ) := mul_le_of_le_one_left F.t_pos.le (by norm_num)
    exact le_trans (by linarith [chance_le (show (0:ℝ)≤4 by norm_num)]) (hv' _ hh le_rfl 0)
  let w := |F.x|
  have hw : 0 < w := abs_pos.mpr hx
  have hw' : (w:ℝ) ≤ F.W := by
    rw [show w = |F.x| from rfl,Int.cast_abs]
    exact F.x_le.trans (mul_le_of_le_one_left F.W_pos.le (by linarith))
  let n := F.m/2
  let h := F.m/4
  have hn : 0 < n := by unfold n; omega
  have hn' : n ≤ F.m := by unfold n; omega
  have hn₁ : F.t/4 < (n:ℝ) := by
    rw [div_lt_iff₀ (by norm_num : (0:ℝ)<4),t]
    exact_mod_cast (show F.m < n*4 by unfold n; omega)
  have hv₁ : |F.v| ≤ 1 := by rw [abs_of_pos F.v_pos]; exact F.v_le
  obtain ⟨D,x,y,hxy,hf⟩ := (hloc n hn' w hw').crossing hw hn (div_pos hθ F.a_pos)
    htilt hv₁ (crossing_condition hθ hr hn₁ hn')
  have hp := hm.free_chance (show 4+2 ≤ θ*(ε/3) by linarith) hn'
    (short_singleton F.W_pos.le _) hf
  have hs : 1/8*F.t ≤ (h:ℝ) := by
    have hh : F.t ≤ 8*(h:ℝ) := by
      unfold t
      exact_mod_cast (show F.m ≤ 8*h by unfold h; omega)
    linarith
  have hd : h+n ≤ F.m := by unfold h n; omega
  have hk : h ≤ F.m-(h+n) := by unfold h n; omega
  have hh : chance 4 ≤ 4*(clocks F.m).real (offer F.m x y (ε*F.a)) := by
    apply hp.trans
    apply attach_window (s := ε/3*F.a) hd D _ _ (by linarith)
    · exact fun i hi hi' => hv _ (hs.trans (Nat.cast_le.mpr hi)) (hi'.trans hd) _
    · exact fun j hj hj' => hv _ (hs.trans (Nat.cast_le.mpr (hk.trans hj))) (by omega) _
  have hdist : |y-x| = |F.x| := by
    rcases hxy with hxy|hxy
    · rw [show y-x=w by omega,abs_of_pos hw]
    rw [show y-x = -w by omega,abs_neg,abs_of_pos hw]
  rw [offer_prob,hdist] at hh
  rw [offer_prob,sub_zero]
  linarith

theorem impossible (hl : 0 < loss (1/4)) (hα : 0 < α) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1/2 ∧ ∃ K : ℝ, 1 ≤ K ∧ ∀ F : Failure α ρ, F.K ≠ K := by
  have hp : 0 < chance 4/4 := by have := chance_pos 4; positivity
  have hp' : chance 4/4 ≤ 1 := by linarith [chance_le (show (0:ℝ)≤4 by norm_num)]
  obtain ⟨ε,hε,h⟩ := no_offer hl hα hp hp'
  let θ := 6/(ε/3)
  have hθ : 0 < θ := by unfold θ; positivity
  have he : 6 ≤ θ*(ε/3) := (div_le_iff₀ (by positivity : 0 < ε/3)).mp le_rfl
  let C := 10+mass 1+θ
  have hC : 0 < C := by unfold C; have := mass_nonneg 1; positivity
  let ρ := min (1/2) (1/4/C)
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hρ' : ρ ≤ 1/2 := min_le_left _ _
  have hr : ρ*C ≤ 1/4 := (le_div_iff₀ hC).mp (min_le_right _ _)
  have hfalse : ∀ᶠ _F in large α ρ, False := by
    filter_upwards [h _ hρ,horizontal hl hα hρ hρ' hε hθ he hr] with F hh he
    exact hh.not_ge he
  obtain ⟨K,hK,hf⟩ := ((eventually_ge_atTop 1).and (eventually_comap.mp hfalse)).exists
  exact ⟨ρ,hρ,hρ',K,hK,fun F he => hf F he⟩

end Failure

end
end KPZ.PressureBlocks
