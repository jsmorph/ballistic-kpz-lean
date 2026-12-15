module

public import KPZ.Centered.Inputs

@[expose] public section

namespace KPZ.Centered

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields Real

variable {c : Constants} {t : ℝ≥0} {x : ℤ} {u A : ℝ}

theorem Room.step (h : Room c (level t x)) (ht : Available c t) (hx : |(x:ℝ)| ≤ t/2)
    (hA : 1 ≤ A) (hu : 1 ≤ u) (hu' : u ≤ (level t x)^c.P.ε)
    (hn : unitCost t x < (t:ℝ)^(1/2+2*c.P.a))
    (ih : ∀ s : ℝ≥0, (t:ℝ)^(1/2:ℝ) ≤ s → 2*s ≤ t →
      Available c s ∧ Concentration s A c.P.p) :
    Relative t x u A c.P.p (strongCost t c.P.ξ x) := by
  obtain ⟨n,s,g⟩ := h.timing t (ht.bounded x) ht.growth x rfl hn
  obtain ⟨hs,hc⟩ := ih s g.duration (by
    rw [g.partition]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast g.number) (zero_le_one.trans g.full))
  let m := c.P.test (level t x) u
  have hm := h.thresholds u hu hu'
  have he := h.probability u hu
  have hm₁ : 1 ≤ m := hu.trans hm.increase
  have hv : 1 ≤ 2*m := by linarith
  have f := g.layout hs.wide hx hm c.hC c.hF h.large
  obtain ⟨hf,h₂⟩ := ht.second x hx
  have hw := (c.P.admissible t).lower x
  let M := A*u^c.P.p*strongCost t c.P.ξ x/(80*m)
  have hm₀ := zero_lt_one.trans_le hm₁
  have hM : 0 < M := by
    have := zero_lt_one.trans_le hA
    have := zero_lt_one.trans_le hu
    have := (beta_pos t).trans_le hw
    unfold M
    positivity
  have hp := hs.uniform A hA hc _ _ f.radius hv (hm.upper.trans g.limit)
  have h₁ := f.resample (hs.lower _ hv) c.hr (hm.upper.trans (g.reach.trans ht.reach))
    (ht.absolute _ hv x hx) hp hM (g.budget hm h.saving (c.P.convert t x) A) hm₁ he.small
    (he.chance n g.count) hf (g.moment hm he c.hJ hA c.P.exponent hw h₂)
  have h₃ : 80*m*M = A*u^c.P.p*strongCost t c.P.ξ x :=
    mul_div_cancel₀ _ (by positivity)
  rw [h₃] at h₁
  exact h₁.trans (mul_le_mul (by norm_num) (exp_le_exp.mpr (neg_le_neg hm.increase))
    (exp_pos _).le (by norm_num))

theorem Available.relative_large (ht : Available c t) (hx : |(x:ℝ)| ≤ t/2)
    (hA : c.F+1 ≤ A) (hu : 1 ≤ u) (hu' : (level t x)^c.P.ε ≤ u) :
    Relative t x u A c.P.p (strongCost t c.P.ξ x) := by
  have hl := zero_lt_one.trans_le (level_one t x)
  have he : level t x ≤ u^(1/c.P.ε) := by
    have h := rpow_le_rpow (by positivity) hu' (one_div_pos.mpr c.P.eps).le
    rwa [← rpow_mul hl.le,mul_one_div_cancel c.P.eps.ne',rpow_one] at h
  have hf := zero_lt_one.trans_le c.hF
  have hu₀ := zero_lt_one.trans_le hu
  refine relative_of_absolute ((c.P.admissible t).lower x) hu c.P.base c.hF
    (ht.absolute _ hu x hx) ?_
  rw [mul_assoc]
  apply mul_le_mul hA _ (by positivity) (by linarith)
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ u^c.q)).trans ?_
  rw [← rpow_add hu₀]
  exact rpow_le_rpow_of_exponent_le hu c.P.tail


theorem Available.close {D : ℝ} (ht : Available c t) (hD : 1 ≤ D)
    (hA : (c.F+1)*D+5 ≤ A) (hh : ∀ L ≥ D, Room c L)
    (ih : D ≤ (t:ℝ) → ∀ s : ℝ≥0, (t:ℝ)^(1/2:ℝ) ≤ s → 2*s ≤ t →
      Available c s ∧ Concentration s A c.P.p) :
    Concentration t A c.P.p (strongCost t c.P.ξ) := by
  have hf := c.hF
  have hA' : c.F+1 ≤ A := by
    linarith [le_mul_of_one_le_right (show 0 ≤ c.F+1 by linarith) hD]
  intro u hu x hx
  change Relative t x u A c.P.p (strongCost t c.P.ξ x)
  rcases le_total (level t x) D with hl|hl
  · refine relative_of_absolute ((c.P.admissible t).lower x) hu c.P.base c.hF
      (ht.absolute _ hu x hx) ?_
    rw [mul_right_comm]
    have hq : c.q ≤ c.P.p := (le_add_of_nonneg_right (one_div_pos.mpr c.P.eps).le).trans c.P.tail
    have h₃ := mul_le_mul_of_nonneg_left hl (show 0 ≤ c.F+1 by linarith)
    exact mul_le_mul (by linarith) (rpow_le_rpow_of_exponent_le hu hq)
        (rpow_nonneg (zero_le_one.trans hu) _) (by linarith)
  rcases le_total ((level t x)^c.P.ε) u with he|he
  · exact ht.relative_large hx hA' hu he
  rcases le_or_gt ((t:ℝ)^(1/2+2*c.P.a)) (unitCost t x) with hr|hr
  · have hl := ht.bounded x
    have h₁ := level_one t x
    exact ht.cone.relative hx (c.P.high hl hr) hu
      (he.trans ((rpow_le_rpow (zero_le_one.trans h₁) hl c.P.eps.le).trans
         (rpow_le_rpow_of_exponent_le (h₁.trans hl) c.P.eps_le)))
      (by linarith [mul_nonneg (by linarith : 0 ≤ c.F+1) (zero_le_one.trans hD)])
      (zero_lt_one.trans_le c.P.exponent)
  exact (hh _ hl).step ht hx (by linarith) hu he hr (ih (hl.trans (ht.bounded x)))

end
end KPZ.Centered
