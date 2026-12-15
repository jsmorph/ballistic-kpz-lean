module

public import KPZ.EnvelopeBoxes.Maximum

@[expose] public section

namespace KPZ.EnvelopeBoxes

open MeasureTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Barrier PressureBlocks BoxBounds Intervals
noncomputable section

variable {t : ℝ≥0} {m D u s a : ℝ} {x y : ℤ}

/-- A single prescribed duration and endpoints, including real duration. -/
theorem point :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {t : ℝ≥0} {a s : ℝ}, Admissible t a → 0 ≤ s →
      ∀ x y : ℤ, |(y:ℝ)-x| ≤ widthAt t a/4+8 → ∀ u : ℝ,
      process.real {ξ | u*a < BoxBounds.Z (clocksAt ξ) s (s+t) x y} ≤ exp (1-u/C) := by
  obtain ⟨K,hK,h⟩ := point_tail
  let C := 2*K+2*speed
  have hC : 1 ≤ C := by unfold C; linarith [speed_pos]
  have hC' := zero_lt_one.trans_le hC
  refine ⟨C,hC,?_⟩
  intro t a s ha hs x y hx u
  rcases le_total u C with hu|hu
  · exact measureReal_le_one.trans (one_le_exp (sub_nonneg.mpr ((div_le_one hC').mpr hu)))
  let n := ⌊(t:ℝ)⌋₊
  have hn : 1 ≤ n := Nat.le_floor (by exact_mod_cast ha.base)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hlo : (n:ℝ) ≤ t := Nat.floor_le t.coe_nonneg
  have hhi : (t:ℝ) < n+1 := Nat.lt_floor_add_one _
  have h₁ : a/t ≤ 2*a/n := (div_le_div_iff₀ ha.time hn').mpr
    (by linarith only [mul_le_mul_of_nonneg_left hlo ha.pos.le,mul_pos ha.pos ha.time])
  have hp := (div_pos ha.pos ha.time).le
  have hw := width_mono hp (hp.trans h₁) h₁
  have hl : widthAt t a ≤ 2*widthAt n (2*a) := by
    have h₂ : (t:ℝ) ≤ 2*n := by linarith only [hhi,show 1 ≤ (n:ℝ) by exact_mod_cast hn]
    unfold widthAt
    linarith only [mul_le_mul_of_nonneg_right h₂ (width_mem hp).1,
      mul_le_mul_of_nonneg_left hw hn'.le]
  have hn'' : (0:ℝ≥0) < n := by exact_mod_cast hn
  have hb : beta n ≤ 2*a := (beta_mono hn'' (by exact_mod_cast hlo)).trans ha.lower
  have hxy : Aimed n x y (2*a) :=
    ⟨hb,by linarith only [hx,hl,ha.width_pos]⟩
  have hh := h n x y _ hxy (u/C)
  have he : Comparison.Endpoint.Except (grid 1 n) (2*exp (-(u/C)))
      (fun ω => cost {x} {y} ω ≤ K*(u/C)*(2*a)) := by
    simpa only [Comparison.Endpoint.Except,not_le] using hh
  have hb' : 2*exp (-(u/C)) ≤ exp (1-u/C) := by
    rw [sub_eq_add_neg,exp_add]
    exact mul_le_mul_of_nonneg_right ((by norm_num : (2:ℝ) ≤ 1+1).trans
      (add_one_le_exp 1)) (exp_pos _).le
  have hi : Inner s s (s+t) n := ⟨le_rfl,by linarith,by linarith,by linarith⟩
  refine le_trans ?_ hb'
  have hg := he.pull (blocks_law hs n)
  refine (real_mono_ae ?_).trans hg
  ·
    filter_upwards [ClockPath.regular_history] with ξ hξ hZ hc
    apply (not_le.mpr hZ)
    apply (Z_inner (w := clocksAt ξ) hξ hi x y).trans
    have h₃ := mul_le_mul_of_nonneg_left
      (one_le_mul_of_one_le_of_one_le ((one_le_div hC').mpr hu) ha.one) speed_pos.le
    have h₄ : (2*K+2*speed)*(u/C)*a = u*a := by change C*(u/C)*a=u*a;field_simp
    linarith only [hc,h₃,h₄]

end
end KPZ.EnvelopeBoxes
