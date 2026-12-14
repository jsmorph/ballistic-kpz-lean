module

public import KPZ.Calibration.Cells

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Calibration

private theorem integral_le_series {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {g : ℤ → Ω → ℝ} {b : ℤ → ℝ}
    (hf : Integrable f μ) (hf' : ∀ ω, 0 ≤ f ω)
    (hg : ∀ j, Integrable (g j) μ) (hg' : ∀ j ω, 0 ≤ g j ω)
    (hb : Summable b) (hu : ∀ j, (∫ ω, g j ω ∂μ) ≤ b j)
    (h : ∀ᵐ ω ∂μ, ∃ j, f ω ≤ g j ω) : (∫ ω, f ω ∂μ) ≤ ∑' j, b j := by
  have hb' (j) := (integral_nonneg (hg' j)).trans (hu j)
  rw [← ENNReal.ofReal_le_ofReal_iff (tsum_nonneg hb'),
    ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall hf'),
    ENNReal.ofReal_tsum_of_nonneg hb' hb]
  have hm (j) := (hg j).aemeasurable.ennreal_ofReal
  apply le_trans (b := ∫⁻ ω, ∑' j, ENNReal.ofReal (g j ω) ∂μ)
  · apply lintegral_mono_ae
    filter_upwards [h] with ω hω
    obtain ⟨j,hj⟩ := hω
    exact (ENNReal.ofReal_le_ofReal hj).trans (le_tsum (fun k => ENNReal.ofReal (g k ω)) j)
  rw [lintegral_tsum hm]
  apply tsum_le_tsum
  intro j
  dsimp only
  rw [← ofReal_integral_eq_lintegral_ofReal (hg j) (Eventually.of_forall (hg' j))]
  exact ENNReal.ofReal_le_ofReal (hu j)

def CellBound (m : ℕ) (q : ℝ) (s : ℝ≥0) (j : ℤ) (b : ℝ) : Prop :=
  ∃ F : Slice → ℝ, Integrable F (clocks s) ∧ (∀ ω, 0 ≤ F ω) ∧
    (∫ ω, F ω ∂clocks s) ≤ b ∧
    ∀ᵐ ω ∂clocks s, ∀ (x y : ℤ) (k : ℕ), x ∈ cell m 0 → y ∈ cell m j →
      passageScore x y ω = ↑k → exp (q * ((k : ℝ) - speed*s)) ≤ F ω

variable {m : ℕ} {q b : ℝ} {s : ℝ≥0} {j : ℤ}

theorem CellBound.mono {B : ℝ} (h : CellBound m q s j b) (hb : b ≤ B) :
    CellBound m q s j B := by
  obtain ⟨F,hi,hn,hu,hf⟩ := h
  exact ⟨F,hi,hn,hu.trans hb,hf⟩

theorem cell_bound (hm : 0 < m) (hq : 0 ≤ q) (s : ℝ≥0) (j : ℤ) :
    CellBound m q s j (cellMGF m q s) := by
  refine ⟨cellWeight m 0 q s,cellWeight_integrable hm 0 hq s,
    fun _ => (exp_pos _).le,le_rfl,?_⟩
  filter_upwards [finite_depth s] with ω hd
  intro x y k hx _ hk
  have he := ((passageScore_eq.mp hk).le_seed (hd x)).trans (seed_le_cellMax hx ω)
  exact exp_monotone (mul_le_mul_of_nonneg_left (sub_le_sub_right (Nat.cast_le.mpr he) _) hq)

theorem cell_step (hm : 0 < m) (hq : 0 ≤ q) {b : ℤ → ℝ} (hb : Summable b)
    (hc : ∀ j, CellBound m q s j (b j)) (t : ℝ≥0) :
    cellMGF m q (s+t) ≤ (∑' j, b j) * cellMGF m q t := by
  choose F hi hn hu he using hc
  have he' := ae_all_iff.mpr he
  have hj := (join_clocks s t).integrable_comp_of_integrable
    (cellWeight_integrable hm 0 hq (s+t))
  unfold cellMGF
  rw [← integral_preserving (join_clocks s t) (measurable_cellWeight _ _ _ _),← tsum_mul_right]
  apply integral_le_series hj (fun _ => (exp_pos _).le)
    (fun j => (hi j).mul_prod (cellWeight_integrable hm j hq t))
    (fun j p => mul_nonneg (hn j p.1) (exp_pos _).le) (hb.mul_right (cellMGF m q t))
  · intro j
    rw [integral_prod_mul,cellWeight_integral]
    exact mul_le_mul_of_nonneg_right (hu j) (cellMGF_pos hm hq t).le
  filter_upwards [cell_join hm s t,Measure.quasiMeasurePreserving_fst.ae he'] with p hp hfp
  obtain ⟨j,x,y,k,hx,hy,hk,hb⟩ := hp
  refine ⟨j,?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right (hfp j x y k hx hy hk) (exp_pos _).le)
  unfold cellWeight
  rw [Function.comp_apply,← exp_add,exp_le_exp,← mul_add,NNReal.coe_add]
  apply mul_le_mul_of_nonneg_left _ hq
  have h : (cellMax m 0 (join p) : ℝ) ≤ k + (cellMax m j p.2 : ℝ) := by exact_mod_cast hb
  linarith

theorem cell_pressure (hm : 0 < m) (hq : 0 ≤ q) (hs : 0 < s)
    {b : ℤ → ℝ} (hb : Summable b) (hc : ∀ j, CellBound m q s j (b j))
    {B : ℝ} (hB : 0 < B) (hu : (∑' j, b j) ≤ B) :
    s * pressure q ≤ log B := by
  have hi (k : ℕ) : cellMGF m q (k*s) ≤ B^k * cellMGF m q 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ,add_mul,one_mul,add_comm (k*s),pow_succ',mul_assoc]
      apply le_trans (cell_step hm hq hb hc _)
      exact mul_le_mul hu ih (cellMGF_pos hm hq _).le hB.le
  have ht : Tendsto (fun k : ℕ => (k:ℝ≥0)*s) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hs
  have hl := ((pressure_limit hq).comp ht).const_mul (s : ℝ)
  have hr := (tendsto_natCast_atTop_atTop.const_div_atTop (log (cellMGF m q 0))).const_add (log B)
  rw [add_zero] at hr
  apply le_of_tendsto_of_tendsto hl hr
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hp : 0 < centeredMGF q (k*s) := by
    rw [centeredMGF_eq]
    exact div_pos (partition_pos hq _) (exp_pos _)
  have he := log_le_log hp ((cellMGF_lower hm hq _).trans (hi k))
  rw [log_mul (pow_pos hB _).ne' (cellMGF_pos hm hq _).ne',log_pow] at he
  simp only [Function.comp_apply,NNReal.coe_mul,NNReal.coe_natCast]
  have := NNReal.coe_pos.mpr hs
  field_simp
  linarith

end Calibration

end
end KPZ
