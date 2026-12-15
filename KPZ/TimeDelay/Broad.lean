module

public import KPZ.TimeDelay.Compact
public import KPZ.BoxBounds.Scale
public import KPZ.RegularLoss.Coefficient

@[expose] public section

namespace KPZ.TimeDelay

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Set Calibration Fields Comparison.Endpoint

variable {t : ℝ≥0} {d p δ C ε k K : ℝ}

def Relative (t : ℝ≥0) (E : ℝ) (ω : Slice) :=
  ∀ i j : ℤ, |(i:ℝ)| ≤ t → |((j:ℝ)-i)/t| ≤ 1/2 →
    |Q0 t i j ω - shapeCost t i j| ≤ (1/2)*shapeCost t i j + E

theorem union {A F q : ℝ} (ht : 0 < t) (hF : F ≤ A)
    (h : Except (clocks t) q (CellRelative (1/2) t (1/2) F 0)) :
    Except (clocks t) ((2*t+1)*q) (Relative t A) := by
  let G := fun i : ℤ => {ω : Slice |
    ¬ CellRelative (1/2) t (1/2) F 0 (relabel (Equiv.addRight i) ω)}
  have hh (i : ℤ) : (clocks t).real (G i) ≤ q :=
    h.pull (relabel_clocks (Equiv.addRight i) t)
  let S := band 0 t
  have hs : (S.card:ℝ) ≤ 2*t+1 := card_band _ t.coe_nonneg
  have hq : 0 ≤ q := measureReal_nonneg.trans (hh 0)
  have he : {ω | ¬ Relative t A ω} ⊆ ⋃ i ∈ S, G i := by
    intro ω hw
    by_contra hω
    apply hw
    intro i j hi hj
    have hi' : i ∈ S := mem_band.mpr (by simpa using hi)
    have hi'' : ω ∉ G i := fun h => hω (mem_iUnion₂.mpr ⟨i,hi',h⟩)
    have hl : CellRelative (1/2) t (1/2) F 0 (relabel (Equiv.addRight i) ω) :=
      not_not.mp hi''
    have hp := (AccuratePair.iff.mp (hl 0 (zero_mem_cell (cellSize_pos ht)) (j-i)
      (by simpa using hj))).2
    simp only [Q0_shift,zero_add,sub_add_cancel,shapeCost,Int.cast_sub,Int.cast_zero,
      sub_zero] at hp
    exact hp.trans (add_le_add le_rfl hF)
  refine (measureReal_mono he (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  apply (Finset.sum_le_sum fun i _ => hh i).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hs hq

theorem margin (hd : 1/3 < d) (hp : 0 < p) (hδ : 0 < δ) (C : ℝ) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ δ ∧ ∀ᶠ t : ℝ≥0 in atTop,
      C*beta t*((t:ℝ)^γ)^p ≤ (t:ℝ)^d := by
  let e := (d-1/3)/2
  have he : 0 < e := half_pos (sub_pos.mpr hd)
  let γ := min δ (e/p)
  have hγ : 0 < γ := by unfold γ;positivity
  have hq : γ*p ≤ e := (le_div_iff₀ hp).mp (min_le_right _ _)
  refine ⟨γ,hγ,min_le_left _ _,?_⟩
  filter_upwards [BoxBounds.beta_power (show 1/3 < d-e by unfold e;linarith) C,
    eventually_ge_atTop 1] with t h ht
  have ht' : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  apply (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ ((t:ℝ)^γ)^p)).trans
  rw [← rpow_mul t.coe_nonneg,← rpow_add (zero_lt_one.trans_le ht')]
  exact rpow_le_rpow_of_exponent_le ht' (by linarith)

theorem relative (hd : 1/3 < d) (he : 0 < ε) :
    ∀ᶠ t : ℝ≥0 in atTop, Except (clocks t) ε (Relative t ((t:ℝ)^d)) := by
  obtain ⟨C,p,δ,hC,hp,hδ,h⟩ := relative_of_growth angular_contraction Centered.tail beta_growth
    (by norm_num : (0:ℝ) < 1/2) (by norm_num) (by norm_num : (1/2:ℝ) < 1)
  obtain ⟨γ,hγ,hγ',hm⟩ := margin hd hp hδ C
  have hlim : Tendsto (fun t : ℝ≥0 => (t:ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hx := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1/γ) (1:ℝ) zero_lt_one).comp
    ((tendsto_rpow_atTop hγ).comp hlim)).const_mul (3*C)
  rw [mul_zero] at hx
  filter_upwards [h,hm,hx.eventually_le_const he,hlim.eventually_ge_atTop 1] with
    t h hm hx ht
  have ht₀ := zero_lt_one.trans_le ht
  have hu := h ((t:ℝ)^γ) (one_le_rpow ht hγ.le) (rpow_le_rpow_of_exponent_le ht hγ')
  apply (union (NNReal.coe_pos.mp ht₀) hm hu).mono
  simp only [Function.comp_apply,neg_one_mul] at hx
  rw [← rpow_mul t.coe_nonneg,mul_one_div_cancel hγ.ne',rpow_one] at hx
  linarith only [hx,mul_le_mul_of_nonneg_right ht (mul_pos hC (exp_pos (-((t:ℝ)^γ)))).le]

end
end KPZ.TimeDelay
