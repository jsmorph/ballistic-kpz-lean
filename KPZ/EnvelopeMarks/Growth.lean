module

public import KPZ.OnePoint.Units
public import KPZ.EnvelopeMarks.Weights

@[expose] public section

namespace KPZ.EnvelopeMarks

open MeasureTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Barrier Centered
noncomputable section

variable {t s : ℝ≥0} {x y : ℤ} {n : ℕ} {ξ q p δ L u a : ℝ}

theorem cube_bounds :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℝ≥0, 1 ≤ t →
      (t:ℝ)^(1/3:ℝ) ≤ C * beta t ∧ beta t ≤ C * (t:ℝ)^(1/3:ℝ) := by
  obtain ⟨_,_,_,_,c,_,_,_,_,hc,_,_,_,_,_,h,_⟩ := fixed_units
  let d := cubeScale 12
  have hd : 0 < d := cubeScale_pos (by norm_num)
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((h.eventually
    (lt_mem_nhds (by linarith : c/2 < c))).and
    (h.eventually (gt_mem_nhds (by linarith : c < 2*c))))
  let C := max (max (2*d/c) (2*c/d)) (max (max (T:ℝ) 1) (speed * √(T:ℝ)))
  have C₁ : 2*d/c ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have C₂ : 2*c/d ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have C₃ : (T:ℝ) ≤ C :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have C₄ : 1 ≤ C :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have C₅ : speed * √(T:ℝ) ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,C₄,?_⟩
  intro t ht
  have h₀ : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have hb := beta_pos t
  have hp := cubeScale_pos (zero_lt_one.trans_le ht)
  rcases le_total t T with he|he
  · have hh := NNReal.coe_le_coe.mpr he
    exact ⟨(rpow_le_self_of_one_le h₀ (by norm_num : (1:ℝ)/3 ≤ 1)).trans
      ((hh.trans C₃).trans (le_mul_of_one_le_right (zero_le_one.trans C₄) (beta_one_le t))),
      (beta_upper ht).trans ((mul_le_mul_of_nonneg_left (sqrt_le_sqrt hh) speed_pos.le).trans
        (C₅.trans (le_mul_of_one_le_right (zero_le_one.trans C₄) (one_le_rpow h₀ (by norm_num)))))⟩
  obtain ⟨hl,hu⟩ := hT t he
  change cubeScale t ≤ C*beta t ∧ beta t ≤ C*cubeScale t
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_right C₁ hb.le)
    rw [div_mul_eq_mul_div,le_div_iff₀ hc]
    have hh : c/2*cubeScale t < d*beta t := (lt_div_iff₀ hp).mp hl
    linarith only [hh]
  apply le_trans _ (mul_le_mul_of_nonneg_right C₂ hp.le)
  rw [div_mul_eq_mul_div,le_div_iff₀ hd]
  have hh : d*beta t < 2*c*cubeScale t := (div_lt_iff₀ hp).mp hu
  linarith only [hh]

theorem eventual_bounds (ha : 0 < a) :
    ∀ᶠ t : ℝ≥0 in atTop,
      (t:ℝ)^(1/3-a) ≤ beta t ∧ beta t ≤ (t:ℝ)^(1/3+a) := by
  obtain ⟨C,hC,h⟩ := cube_bounds
  filter_upwards [eventually_ge_atTop 1,(NNReal.tendsto_coe_atTop.mpr tendsto_id).eventually
    ((tendsto_rpow_atTop ha).eventually_ge_atTop C)] with t ht he
  have hp := NNReal.coe_pos.mpr (zero_lt_one.trans_le ht)
  rw [rpow_sub hp,div_le_iff₀ (by positivity),rpow_add hp]
  exact ⟨(h _ ht).1.trans (by rw [mul_comm];exact mul_le_mul_of_nonneg_left he (beta_pos _).le),
    (h _ ht).2.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left he (by positivity))⟩

theorem gain_beta (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, ∀ s t : ℝ≥0, 1 ≤ s → t = n*s →
      (n:ℝ)^(1/3-a)*beta s ≤ beta t := by
  obtain ⟨C,hC,h⟩ := cube_bounds
  have hC₀ := zero_lt_one.trans_le hC
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      ((tendsto_rpow_atTop ha).eventually_ge_atTop (C*C))] with n hn he s t hs ht
  have ht' : 1 ≤ t := ht.symm ▸ one_le_mul_of_one_le_of_one_le (by exact_mod_cast hn) hs
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hv := (h t ht').1
  rw [ht,NNReal.coe_mul,NNReal.coe_natCast,mul_rpow hn'.le s.coe_nonneg] at hv
  rw [rpow_sub hn',div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have hh := mul_le_mul_of_nonneg_left (h s hs).2 (by positivity : 0 ≤ (n:ℝ)^(1/3:ℝ))
  rw [ht]
  linarith only [hh,mul_le_mul_of_nonneg_left hv hC₀.le,
    mul_le_mul_of_nonneg_left (show C*C ≤ (n:ℝ)^a from he) (beta_pos (n*s)).le]

end
end KPZ.EnvelopeMarks
