module

public import KPZ.Fields.Cell
public import KPZ.Fields.MeanLower

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration

variable {t : ℝ≥0} {a b : ℝ} {ω : Slice}

def Central (t : ℝ≥0) (e : ℝ) (ω : Slice) : Prop :=
  ∀ x ∈ Finset.Icc (0 : ℤ) (2 * cellSize t), ∀ y ∈ Finset.Icc (0 : ℤ) (2 * cellSize t),
    |Q0 t x y ω| ≤ e

theorem Central.mono (h : Central t a ω) (hab : a ≤ b) : Central t b ω :=
  fun x hx y hy => (h x hx y hy).trans hab

theorem central_measurable (t : ℝ≥0) (e : ℝ) : MeasurableSet {ω | Central t e ω} := by
  simp only [Central,Set.ofPred_forall]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_le (continuous_abs.measurable.comp (measurable_Q0 _ _ _)) measurable_const

/-- Uniform error in one fixed bounded window in spatial-width units. -/
def WindowTail : Prop :=
  ∃ C p δ : ℝ, 0 < C ∧ 0 < p ∧ 0 < δ ∧ ∀ᶠ t : ℝ≥0 in atTop,
    ∀ u : ℝ, 1 ≤ u → u ≤ (t : ℝ)^δ →
      (clocks t).real {ω | ¬Central t (C * beta t * u^p) ω} ≤ C * exp (-u)

theorem WindowTail.mean (hw : WindowTail) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ t : ℝ≥0 in atTop,
      ∀ x ∈ Finset.Icc (0 : ℤ) (2 * cellSize t), B t x ≤ D * beta t := by
  obtain ⟨C,p,δ,hC,_,hδ,h⟩ := hw
  let d := ⌈max p (1/δ)⌉₊
  have hd : max p (1/δ) ≤ (d : ℝ) := Nat.le_ceil _
  let A := C+speed
  have hv := speed_pos
  have hA : 0 < A := by unfold A; positivity
  have hs : 0 ≤ ∑' n, weight d n := tsum_nonneg (weight_nonneg _)
  refine ⟨A * (1+C * ∑' n, weight d n),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,h,cutoff_large hδ (C := C)]
    with t ht hk hcut x hx
  obtain ⟨N,hN,hN',_⟩ := hcut
  have ht₁ : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hβ := beta_pos t
  let E : ℕ → Set Slice := fun n =>
    {ω | ¬Central t (C * beta t * ((n : ℝ)+1)^p) ω}
  have hm (n : ℕ) : MeasurableSet (E n) := (central_measurable _ _).compl
  have hr (n : ℕ) (hn : n < N+1) : (clocks t).real (E n) ≤ C * exp (-((n : ℝ)+1)) := by
    have hn' : (n : ℝ) ≤ N := by exact_mod_cast (Nat.le_of_lt_succ hn)
    exact hk _ (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by linarith)
  obtain ⟨hi,he⟩ := fee_mean d hC.le hm hr
  have hc : Q0 t 0 x ≤ fun ω => A * beta t * fee d E (N+1) ω := by
    intro ω
    by_cases hω : ω ∈ E N
    · have hd' : 1 ≤ δ*(d : ℝ) := by
        rw [mul_comm]
        exact (div_le_iff₀ hδ).mp ((le_max_right _ _).trans hd)
      have hs' : (t : ℝ) ≤ fee d E (N+1) ω := by
        apply le_trans _ (fee_bad d (Nat.lt_succ_self _) hω)
        have hu := rpow_le_rpow_of_exponent_le ht₁ hd'
        rw [rpow_one,rpow_mul t.coe_nonneg,rpow_natCast] at hu
        exact hu.trans (pow_le_pow_left₀ (by positivity) hN' d)
      exact (sub_le_self _ (score0_nonneg _ _ _)).trans (mul_le_mul
        ((le_add_of_nonneg_left hC.le).trans (le_mul_of_one_le_right hA.le (beta_one_le _)))
        hs' t.coe_nonneg (by positivity))
    obtain ⟨n,_,hg,hf⟩ := fee_good d (B := E) (N := N+1)
      (ω := ω) ⟨N,Nat.lt_succ_self _,hω⟩
    have h0 : Central t (C * beta t * ((n : ℝ)+1)^p) ω := not_not.mp hg
    have he' := rpow_le_rpow_of_exponent_le (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) n))
      ((le_max_left _ _).trans hd)
    rw [rpow_natCast] at he'
    exact ((le_abs_self _).trans (h0 0 (by simp) x hx)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hv.le) hβ.le)
        (he'.trans hf) (by positivity) (by positivity))
  have hb : B t x ≤ ∫ ω, A * beta t * fee d E (N+1) ω ∂clocks t :=
    integral_mono (Q0_integrable _ _ _) (hi.const_mul _) hc
  rw [integral_const_mul] at hb
  rw [mul_right_comm A _ (beta t)]
  exact hb.trans (mul_le_mul_of_nonneg_left he (by positivity))

end
end KPZ.Fields
