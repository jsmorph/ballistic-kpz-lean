module

public import KPZ.Depth
public import KPZ.Clocks
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace KPZ

open MeasureTheory Real
open scoped NNReal ENNReal
noncomputable section

def branching (z : ℝ) := 3 * exp z

private theorem depth_sum_step (r : History) (x : ℤ) (z : ℝ) :
    exp (z * depth (x :: r) x) ≤ exp z *
      (exp (z * depth r (x-1)) + exp (z * depth r x) + exp (z * depth r (x+1))) := by
  rw [depth, ite_eq_left rfl, Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_comm, exp_add]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  have hl := exp_pos (z * depth r (x-1))
  have hm := exp_pos (z * depth r x)
  have hr := exp_pos (z * depth r (x+1))
  rcases max_choice (max (depth r (x-1)) (depth r x)) (depth r (x+1)) with e|e
  · rw [e]
    rcases max_choice (depth r (x-1)) (depth r x) with d|d <;> rw [d] <;> linarith
  · rw [e]; linarith

theorem depth_sum_bound (B : Box) (n : ℕ) (x : ℤ) (z : ℝ) :
    ∑ r ∈ words B n, exp (z * depth r x) ≤ ((B.card : ℝ) + branching z)^n := by
  induction n generalizing x with
  | zero => simp [words,depth]
  | succ n ih =>
    let L := ((B.card : ℝ) + branching z)^n
    have hL : 0 ≤ L := by unfold L branching; positivity
    have hB : 0 ≤ branching z * L := by unfold branching; positivity
    rw [words_sum_succ]
    calc
      _ ≤ ∑ i ∈ B, (L + if i = x then branching z * L else 0) := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases e : i = x
        · subst i
          rw [ite_eq_left rfl]
          apply le_add_of_nonneg_of_le hL
          apply le_trans (Finset.sum_le_sum fun r _ => depth_sum_step r x z)
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
            branching, mul_comm 3, mul_assoc]
          apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
          unfold L
          linarith only [ih (x-1), ih x, ih (x+1)]
        · simpa [depth,e,L] using ih x
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_eq',
          pow_succ', add_mul]
        apply add_le_add le_rfl
        split <;> first | exact le_rfl | exact hB

theorem depth_moment (B : Box) (t : ℝ≥0) (x : ℤ) (z : ℝ) :
    ∫⁻ r, ENNReal.ofReal (exp (z * depth r x)) ∂historyLaw B t ≤
      ENNReal.ofReal (exp (branching z * t)) := by
  have hv : 0 ≤ (B.card : ℝ) + branching z := by unfold branching; positivity
  have h := weight_moment B.card t hv
  rw [add_comm (B.card : ℝ), add_sub_cancel_right, add_comm] at h
  rw [history_integral, ← h]
  refine tsum_le_tsum fun n => mul_le_mul_right ?_ _
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => (exp_pos _).le)]
  exact ENNReal.ofReal_le_ofReal (depth_sum_bound B n x z)

theorem Consistent.sublist {ω : Slice} (h : Consistent ω) {A B : Box} (hab : A ⊆ B) :
    (ω A).Sublist (ω B) := by
  rw [← h A B hab]
  exact restrict_sublist _ _

theorem lintegral_sup_history (t : ℝ≥0) (g : History → ℝ≥0∞)
    (hg : ∀ {r s}, r.Sublist s → g r ≤ g s) :
    ∫⁻ ω, ⨆ B, g (ω B) ∂clocks t = ⨆ B, ∫⁻ r, g r ∂historyLaw B t := by
  classical
  let F (B : Box) (ω : Slice) := if Consistent ω then g (ω B) else 0
  have hm : Monotone F := by
    intro A B h ω
    unfold F
    split
    next hc => exact hg (hc.sublist h)
    next => exact le_rfl
  have ha (B : Box) : (fun ω : Slice => g (ω B)) =ᵐ[clocks t] F B := by
    filter_upwards [clocks_consistent t] with ω hc
    simp [F,hc]
  have hf (B : Box) : AEMeasurable (F B) (clocks t) :=
    (Measurable.of_discrete (f := g) |>.comp (clocks_in t B).measurable).aemeasurable.congr (ha B)
  calc
    _ = ∫⁻ ω, ⨆ B, F B ω ∂clocks t := by
      apply lintegral_congr_ae
      filter_upwards [clocks_consistent t] with ω hc
      simp [F,hc]
    _ = _ := by
      rw [lintegral_iSup_directed hf hm.directed_le]
      apply iSup_congr
      intro B
      rw [← lintegral_congr_ae (ha B)]
      exact (clocks_in t B).lintegral_comp .of_discrete

def depthExp (x : ℤ) (z : ℝ) (ω : Slice) :=
  ⨆ B : Box, ENNReal.ofReal (exp (z * depth (ω B) x))

theorem depthExp_measurable (x : ℤ) (z : ℝ) : Measurable (depthExp x z) :=
  Measurable.iSup fun B => (show Measurable (fun r : History =>
    ENNReal.ofReal (exp (z * depth r x))) from .of_discrete).comp (measurable_pi_apply B)

theorem depthExp_bound (t : ℝ≥0) (x : ℤ) {z : ℝ} (hz : 0 ≤ z) :
    ∫⁻ ω, depthExp x z ω ∂clocks t ≤ ENNReal.ofReal (exp (branching z * t)) := by
  unfold depthExp
  rw [lintegral_sup_history t (fun r => ENNReal.ofReal (exp (z * depth r x)))]
  · exact iSup_le fun B => depth_moment B t x z
  · intro r s h
    exact ENNReal.ofReal_le_ofReal (exp_monotone (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (depth_mono h x)) hz))

theorem word_bound (t : ℝ≥0) (x : ℤ) (m : ℕ) :
    clocks t {ω | ∃ B w, Path (ω B) x w ∧ m ≤ w.length} ≤
      min 1 (ENNReal.ofReal (exp (3 * exp 1 * t - m))) := by
  refine le_min prob_le_one ?_
  apply le_trans (b := clocks t {ω | ENNReal.ofReal (exp m) ≤ depthExp x 1 ω})
  · apply measure_mono
    rintro ω ⟨B,w,hw,hm⟩
    rw [Set.mem_ofPred_eq,depthExp]
    apply le_iSup_of_le B
    rw [one_mul]
    exact ENNReal.ofReal_le_ofReal (exp_monotone (Nat.cast_le.mpr (hm.trans hw.le_depth)))
  · rw [exp_sub, ENNReal.ofReal_div_of_pos (exp_pos _)]
    exact (meas_ge_le_lintegral_div (depthExp_measurable x 1).aemeasurable
      (ENNReal.ofReal_pos.mpr (exp_pos _)).ne' ENNReal.ofReal_ne_top).trans
        (ENNReal.div_le_div_right (depthExp_bound t x zero_le_one) _)

def FiniteDepth (ω : Slice) (x : ℤ) : Prop := ∃ n, ∀ B, depth (ω B) x ≤ n

theorem finite_depth (t : ℝ≥0) : ∀ᵐ ω ∂clocks t, ∀ x, FiniteDepth ω x := by
  refine ae_all_iff.mpr fun x => ?_
  have hi := (depthExp_bound t x zero_le_one).trans_lt ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top (depthExp_measurable x 1) hi.ne] with ω hω
  refine ⟨⌈(depthExp x 1 ω).toReal⌉₊, fun B => Nat.cast_le (α := ℝ) |>.mp ?_⟩
  apply le_trans _ (Nat.le_ceil _)
  have h : ENNReal.ofReal (exp (1 * depth (ω B) x)) ≤ depthExp x 1 ω :=
    le_iSup (fun C => ENNReal.ofReal (exp (1 * depth (ω C) x))) B
  have he := ENNReal.toReal_mono hω.ne h
  rw [ENNReal.toReal_ofReal (exp_pos _).le,one_mul] at he
  exact (le_add_of_nonneg_right zero_le_one).trans ((add_one_le_exp _).trans he)

end
end KPZ
