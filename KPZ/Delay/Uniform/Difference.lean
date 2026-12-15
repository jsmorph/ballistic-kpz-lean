module

public import KPZ.Delay.Uniform.Contact
public import KPZ.Response.EndpointCoupling

@[expose] public section

namespace KPZ.Delay.Uniform

open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Response Equilibrium
noncomputable section

variable {ρ : ProbabilityMeasure Profile} {ω : Slice} {t n s T : ℝ≥0} {m M U L H : ℕ}
  {x y d : ℤ} {p q : History} {A B C D ε u r δ η : ℝ}

theorem coupled (hρ : StationarySlopes ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ≥0, 1 ≤ T → ∀ m : ℕ,
      NormBound (coupling ρ T) (coupledError m) 1 (m*(C*beta T/spatialWidth T)) := by
  obtain ⟨C,hC,h⟩ := Mixing.coding hρ
  refine ⟨C,hC,fun T hT m => ?_⟩
  have hm := (realSlopes_law ρ).prod (MeasurePreserving.id (clocks T))
  have hn := NormBound.finset_sum le_rfl
    (fun i : ℕ => (h T hT (0+i)).comp hm) (Finset.range m)
  rw [Finset.card_range] at hn
  apply hn.congr
  filter_upwards [stationary_increment (ρ := ρ) T 0 m,
    Measure.quasiMeasurePreserving_snd.ae (regular_ae T)] with p hp hr
  simp only [Function.comp_apply,Response.increment,zero_add,Pi.sub_apply,walk_zero,sub_zero] at hp
  simp only [Function.comp_apply,sum_gradientGap,← hp,coupledError,coupledSlopes,coupledFlat]
  simp only [Prod.map,id_eq,outputIncrement,zero_add,evolved_zero hr,flatIncrement]

theorem stationary_four (hρ : StationarySlopes ρ) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℝ≥0, 1 ≤ n → ∀ m : ℕ, (m:ℝ) ≤ spatialWidth n →
      NormBound (stationaryLaw ρ) (walk m) 4 (B*beta n) := by
  obtain ⟨B,hB,h⟩ := Brownian.stationary_window hρ
  refine ⟨B,hB,fun n hn m hm => (h n hn m hm).mono_ae (measurable_walk _).aestronglyMeasurable ?_⟩
  exact ae_of_all _ fun x => (le_windowSup _ (show (m:ℤ) ∈ window 0 m by simp) x).trans
    (le_abs_self _)

theorem difference :
    ∃ C : ℝ, 0 < C ∧ ∀ n T : ℝ≥0, 1 ≤ n → n ≤ T → ∀ m : ℕ, (m:ℝ) ≤ spatialWidth n →
      (∫ ω, |flatIncrement m ω| ∂clocks T) ≤ C*beta n := by
  obtain ⟨ρ,hρ⟩ := stationary_slopes
  obtain ⟨C,hC,h⟩ := coupled hρ
  obtain ⟨B,hB,h'⟩ := stationary_four hρ
  refine ⟨B+C,by positivity,fun n T hn hnT m hm => ?_⟩
  have h₀ := zero_lt_one.trans_le hn
  have hw := spatialWidth_pos (h₀.trans_le hnT)
  have ht := beta_pos T
  have hi := (h' n hn m hm).down (by norm_num : (1:ℝ≥0∞) ≤ 4)
  have hh := ((hi.comp (coupledSlopes_law hρ T)).sub (h T (hn.trans hnT) m) le_rfl).abs.mean le_rfl
  simp only [Pi.sub_apply,Function.comp_apply,coupledError,sub_sub_cancel] at hh
  rw [← integral_preserving (coupledFlat_law ρ T) (show Measurable (fun ω => |flatIncrement m ω|) by fun_prop)]
  apply ((le_abs_self _).trans hh).trans
  have he := (spatialWidth_ratio h₀ hnT).2
  rw [div_le_div_iff₀ hw ht] at he
  rw [add_mul]
  apply add_le_add le_rfl
  rw [← mul_div_assoc,div_le_iff₀ hw]
  linarith only [mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hm ht.le).trans he) hC.le]

theorem close (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ n T : ℝ≥0, 1 ≤ n → K*n ≤ (T:ℝ) →
      ∀ m : ℕ, (m:ℝ) ≤ spatialWidth n →
        (clocks T).real {ω | δ*beta T < |flatIncrement m ω|} ≤ ε := by
  obtain ⟨C,hC,h⟩ := difference
  obtain ⟨c,η,hc,hη,hg⟩ := beta_growth
  obtain ⟨K,hK,hK'⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((tendsto_rpow_atTop hη).eventually_ge_atTop (C/(ε*δ*c)))).exists
  refine ⟨K,hK,fun n T hn hT m hm => ?_⟩
  have hnT : n ≤ T := NNReal.coe_le_coe.mp ((le_mul_of_one_le_left n.coe_nonneg hK).trans hT)
  have hi := ((flatLevel_two T m).sub (flatLevel_two T 0)).integrable (by norm_num)
  have hj : Integrable (fun ω => |flatIncrement m ω|) (clocks T) := hi.abs
  have hb := beta_pos T
  have ht := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun _ => abs_nonneg _) hj (δ*beta T)
  refine le_trans (b := (clocks T).real {ω | δ*beta T ≤ |flatIncrement m ω|})
    (measureReal_mono (by intro ω hω; exact (show δ*beta T < |flatIncrement m ω| from hω).le)
      (measure_ne_top _ _)) ?_
  apply le_of_mul_le_mul_left _ (mul_pos hδ hb)
  apply (ht.trans (h n T hn hnT m hm)).trans
  have hs := NNReal.coe_pos.mpr (zero_lt_one.trans_le hn)
  have hx := (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (zero_le_one.trans hK) ((le_div_iff₀ hs).mpr hT) hη.le) hc.le).trans
      (hg n T hn hnT)
  have hy := (div_le_iff₀ (by positivity)).mp hK'
  have hn' := beta_pos n
  linarith only [mul_le_mul_of_nonneg_right hy hn'.le,
    mul_le_mul_of_nonneg_left ((le_div_iff₀ hn').mp hx) (mul_pos hε hδ).le]

end
end KPZ.Delay.Uniform
