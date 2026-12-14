module

public import KPZ.Calibration.Cells
public import KPZ.Calibration.Pressure

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Calibration

def connections (m : ℕ) (n : ℝ≥0) (b : ℝ) : Set Slice :=
  {ω | ∀ x ∈ cell m 0, ∃ k : ℕ, passageScore 0 x ω = ↑k ∧ speed*n - (k : ℝ) ≤ b}

def Crossing (m : ℝ≥0 → ℕ) : Prop :=
  ∃ C p : ℝ, 0 < C ∧ 0 < p ∧ ∀ᶠ n in atTop, 0 < m n ∧
    p ≤ (clocks n).real (connections (m n) n (C * beta n))

theorem connections_measurable (m : ℕ) (n : ℝ≥0) (b : ℝ) :
    MeasurableSet (connections m n b) := by
  simp only [connections,Set.ofPred_forall,Set.ofPred_exists]
  exact MeasurableSet.iInter fun x => MeasurableSet.iInter fun _ =>
    MeasurableSet.iUnion fun k => (passageScore_measurable 0 x k).inter
      (measurableSet_setOfPred.mpr measurable_const)

theorem seed_centered_integrable {q : ℝ} (hq : 0 ≤ q) (s : ℝ≥0) :
    Integrable (fun ω => exp (q * ((seed 0 ω : ℝ) - speed*s))) (clocks s) := by
  simp only [mul_sub,exp_sub]
  exact (seed_exp_integrable s 0 hq).div_const _

theorem prepend_cell {m : ℕ} (hm : 0 < m) {q : ℝ} (hq : 0 ≤ q)
    (n s : ℝ≥0) (b : ℝ) :
    (clocks n).real (connections m n b) * cellMGF m q s ≤
      exp (q*b) * centeredMGF q (n+s) := by
  let F := (connections m n b).indicator (fun _ => (1 : ℝ))
  let G (ω : Slice) := exp (q * ((seed 0 ω : ℝ) - speed*(n+s : ℝ≥0)))
  have hF : Integrable F (clocks n) :=
    (integrable_const _).indicator (connections_measurable m n b)
  have hG := (join_clocks n s).integrable_comp_of_integrable (seed_centered_integrable hq (n+s))
  have he : ∫ ω, F ω ∂clocks n = (clocks n).real (connections m n b) :=
    integral_indicator_one (connections_measurable m n b)
  have hj : (∫ p, G (join p) ∂(clocks n).prod (clocks s)) = centeredMGF q (n+s) :=
    integral_preserving (join_clocks n s) (f := G) (by unfold G; fun_prop)
  rw [← he,cellMGF,← integral_prod_mul,← hj,← integral_const_mul]
  apply integral_mono_ae (hF.mul_prod (cellWeight_integrable hm 0 hq s)) (hG.const_mul _)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (clocks_consistent n),
    Measure.quasiMeasurePreserving_snd.ae (clocks_consistent s),
    Measure.quasiMeasurePreserving_snd.ae (finite_depth s),
    (join_clocks n s).quasiMeasurePreserving.ae (finite_depth (n+s))] with p hω hη hd hj
  change F p.1 * cellWeight m 0 q s p.2 ≤ exp (q*b) * G (join p)
  by_cases h : p.1 ∈ connections m n b
  · obtain ⟨x,hx,he⟩ := cell_maximum hm 0 p.2
    obtain ⟨k,hk,hs⟩ := h x hx
    obtain ⟨B,w,hw,ex,es⟩ := score_has_path hk
    have hh := continue_path hw hω hη (hd _) (hj 0)
    rw [ex,es] at hh
    have ht : (k : ℝ) + seed x p.2 ≤ seed 0 (join p) := by exact_mod_cast hh
    unfold F G cellWeight
    rw [Set.indicator_of_mem h,one_mul,← exp_add,exp_le_exp,← mul_add,NNReal.coe_add,he]
    apply mul_le_mul_of_nonneg_left _ hq
    linarith
  · unfold F G
    rw [Set.indicator_of_notMem h,zero_mul]
    positivity

theorem Crossing.bound {m : ℝ≥0 → ℕ} (h : Crossing m) {z : ℝ} (hz : 0 ≤ z) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, 0 < m n ∧ ∀ s : ℝ≥0,
      cellMGF (m n) (z/beta n) s ≤ K * centeredMGF (z/beta n) (n+s) := by
  obtain ⟨C,p,_,hp,hc⟩ := h
  refine ⟨exp (z*C)/p,by positivity,?_⟩
  filter_upwards [hc] with n hn
  refine ⟨hn.1,fun s => ?_⟩
  have hq := div_nonneg hz (beta_pos n).le
  have hu := (mul_le_mul_of_nonneg_right hn.2 (cellMGF_pos hn.1 hq s).le).trans
    (prepend_cell hn.1 hq n s (C*beta n))
  rw [show z/beta n * (C*beta n) = z*C by field_simp [(beta_pos n).ne']] at hu
  rw [div_mul_eq_mul_div,le_div_iff₀ hp,mul_comm]
  exact hu

theorem centeredMGF_pos {q : ℝ} (hq : 0 ≤ q) (t : ℝ≥0) : 0 < centeredMGF q t := by
  rw [centeredMGF_eq]
  exact div_pos (partition_pos hq _) (exp_pos _)

theorem centeredMGF_super {q : ℝ} (hq : 0 ≤ q) (s t : ℝ≥0) :
    centeredMGF q s * centeredMGF q t ≤ centeredMGF q (s+t) := by
  rw [centeredMGF_eq,centeredMGF_eq,centeredMGF_eq,div_mul_div_comm,
    ← exp_add,NNReal.coe_add,mul_add]
  exact div_le_div_of_nonneg_right (partition_mul_le hq _ _) (exp_pos _).le

theorem centeredMGF_blocks {q : ℝ} (hq : 0 ≤ q) (s : ℝ≥0) (k : ℕ) :
    centeredMGF q s ^ k ≤ centeredMGF q (k*s) := by
  induction k with
  | zero =>
    simpa [centeredMGF_eq] using partition_one_le hq 0
  | succ k ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact (mul_le_mul_of_nonneg_right ih (centeredMGF_pos hq _).le).trans (centeredMGF_super hq _ _)

theorem Crossing.lower {m : ℝ≥0 → ℕ} (h : Crossing m) {z : ℝ} (hz : 0 < z) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, ∀ T : ℝ≥0, 1 ≤ T →
      exp (-(K*T)) ≤ centeredMGF (z/beta n) (T*n) := by
  obtain ⟨C,p,hC,hp,hc⟩ := h
  obtain ⟨n₀,h₀⟩ := eventually_atTop.mp hc
  let K := 2*z*C + |log p|
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_ge_atTop n₀,eventually_gt_atTop 0] with n hn hn'
  intro T hT
  let k := ⌊T⌋₊
  let s := T*n/k
  have hk : (0 : ℝ≥0) < k := Nat.cast_pos.mpr (Nat.floor_pos.mpr hT)
  have hkT : (k : ℝ≥0) ≤ T := Nat.floor_le (by positivity)
  have hTk : T ≤ 2*(k : ℝ≥0) := by
    have h1 : (1 : ℝ≥0) ≤ k := by exact_mod_cast Nat.floor_pos.mpr hT
    exact (Nat.lt_floor_add_one T).le.trans (by rw [two_mul]; exact add_le_add le_rfl h1)
  have hs : n ≤ s := (le_div_iff₀ hk).mpr (by rw [mul_comm]; gcongr)
  have hs' : s ≤ 2*n := (div_le_iff₀ hk).mpr
    (by rw [mul_right_comm 2]; exact mul_le_mul_of_nonneg_right hTk (by positivity))
  have hb := (beta_mono (hn'.trans_le hs) hs').trans (beta_doubling hn')
  have hq := (div_pos hz (beta_pos n)).le
  have ht : exp (-K) ≤ centeredMGF (z/beta n) s := by
    obtain ⟨hm,hp'⟩ := h₀ s (hn.trans hs)
    have h1 : 1 ≤ cellMGF (m s) (z/beta n) 0 := by
      apply le_trans _ (cellMGF_lower hm hq 0)
      simpa [centeredMGF_eq] using partition_one_le hq 0
    have h2 := prepend_cell hm hq s 0 (C*beta s)
    rw [add_zero] at h2
    have h3 := (mul_le_mul hp' h1 zero_le_one measureReal_nonneg).trans h2
    rw [mul_one] at h3
    have h4 := log_le_log hp h3
    rw [log_mul (exp_pos _).ne' (centeredMGF_pos hq s).ne',log_exp] at h4
    have h5 : z/beta n * (C*beta s) ≤ 2*z*C := by
      apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hC.le) hq)
      have := beta_pos n
      exact le_of_eq (by field_simp)
    rw [← le_log_iff_exp_le (centeredMGF_pos hq s)]
    unfold K
    linarith [neg_le_abs (log p)]
  have he : (k : ℝ≥0)*s = T*n := mul_div_cancel₀ _ hk.ne'
  rw [← he]
  apply le_trans _ (centeredMGF_blocks hq s k)
  apply le_trans _ (pow_le_pow_left₀ (exp_pos _).le ht k)
  rw [← exp_nat_mul,exp_le_exp,mul_neg,neg_le_neg_iff,mul_comm K]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hkT) hK.le

end Calibration

end
end KPZ
