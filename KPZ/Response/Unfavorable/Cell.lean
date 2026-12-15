module

public import KPZ.Response.Unfavorable.Basic

@[expose] public section

namespace KPZ.Response.Unfavorable

open MeasureTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Force
noncomputable section

variable {t : ℝ≥0} {m : ℕ} {J : Box} {D a b : ℝ}

theorem cell_loss (hm : 0 < m) (ha : 0 < a)
    (h : cellMGF m (a/beta t) t ≤ exp (-b)) (j : ℤ) (E B : Box) :
    1 - exp (-b/2) ≤
      (historyLaw B t).real (low (cell m j) E (speed*t - b/2/a * beta t)) := by
  have ht := beta_pos t
  have hf := mul_meas_ge_le_integral_of_nonneg (f := cellWeight m j (a/beta t) t)
    (ae_of_all _ fun _ => (exp_pos _).le)
    (cellWeight_integrable hm j (div_pos ha ht).le t) (exp (-b/2))
  rw [cellWeight_integral] at hf
  have hh : (clocks t).real {ω | exp (-b/2) ≤ cellWeight m j (a/beta t) t ω} ≤
      exp (-b/2) := by
    apply le_of_mul_le_mul_left _ (exp_pos (-b/2))
    exact (hf.trans h).trans_eq (by rw [← exp_add]; ring_nf)
  have hx : (historyLaw B t).real (low (cell m j) E (speed*t - b/2/a * beta t))ᶜ ≤
      exp (-b/2) := by
    rw [← (clocks_in t B).measureReal_preimage MeasurableSet.of_discrete.nullMeasurableSet]
    apply le_trans _ hh
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [finite_depth t] with ω hd
    intro hω
    by_contra hn
    apply hω
    intro x hx w hw _
    have hs : (score w:ℝ) ≤ cellMax m j ω := Nat.cast_le.mpr
      ((hw.le_best.trans ((hd x).le_seed B)).trans (seed_le_cellMax hx ω))
    change ¬exp (-b/2) ≤ exp (a/beta t * ((cellMax m j ω:ℝ)-speed*t)) at hn
    rw [exp_le_exp,not_le,div_mul_eq_mul_div,div_lt_iff₀ ht] at hn
    apply hs.trans_lt
    rw [div_mul_eq_mul_div,lt_sub_iff_add_lt,← lt_sub_iff_add_lt',div_lt_iff₀ ha]
    linarith only [hn]
  rw [probReal_compl_eq_one_sub MeasurableSet.of_discrete] at hx
  linarith only [hx]

private theorem cell_cover {K : ℝ≥0} (ht : 0 < t) (hK : 1 ≤ K) (hD : 0 ≤ D)
    (hJ : Compact t D J) (x : ℤ) (hx : x ∈ J) :
    ∃ j ∈ window 0 ⌈1+D*K⌉₊, x ∈ cell (cellSize (t/K)) j := by
  have hp := div_pos ht (zero_lt_one.trans_le hK)
  have hm := cellSize_pos hp
  have hw := spatialWidth_pos hp
  have he := mem_cell hm x
  have hj := cell_index_bound hm he hw (Nat.le_ceil _)
  refine ⟨_,?_,he⟩
  have hh : |(x:ℝ)|/spatialWidth (t/K) ≤ D*K := by
    rw [div_le_iff₀ hw,mul_assoc]
    exact (hJ x hx).trans (mul_le_mul_of_nonneg_left (width_div ht hK) hD)
  rw [mem_window,sub_zero,← Nat.cast_le (α := ℝ),cast_abs_int]
  exact (hj.trans (add_le_add_right hh _)).trans (Nat.le_ceil _)

/-- A deficit of the exponential moment of a short cell gives a simultaneous
free-end loss on every fixed compact set of starting sites. -/
theorem compact_loss (hg : BetaGrowth) (hu : BetaUpperGrowth) (hk : LocalKernel 0.99) :
    ∃ a : ℝ, 0 < a ∧ ∀ D : ℝ, 0 < D → ∃ b : ℝ, 0 < b ∧
      ∀ᶠ t : ℝ≥0 in atTop, ∀ J, Compact t D J → ∀ E B : Box,
        b ≤ (historyLaw B t).real (low J E (speed*t - a*beta t)) := by
  obtain ⟨K,hK,q,c,hq,hc,h⟩ := cell_deficit hg hu hk
  refine ⟨c/2/q,by positivity,fun D hD => ?_⟩
  let I := window 0 ⌈1+D*K⌉₊
  have hp : 0 < 1 - exp (-c/2) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  refine ⟨(1 - exp (-c/2))^I.card,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with t hh ht J hJ E B
  have hm := cellSize_pos (div_pos ht (zero_lt_one.trans_le hK))
  let U := fun j => low (cell (cellSize (t/K)) j) E (speed*t - c/2/q * beta t)
  refine (harris_family hp.le B t U (fun _ => low_down ..)
    (fun j => cell_loss hm hq hh j E B) I).trans (measureReal_mono ?_)
  intro p hp x hx
  obtain ⟨j,hj,hx'⟩ := cell_cover ht hK hD.le hJ x hx
  exact hp j hj x hx'

end
end KPZ.Response.Unfavorable
