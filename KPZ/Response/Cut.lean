module

public import KPZ.Response.Radius

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

private theorem dyadic_bound {f : ℕ → ℝ} {C : ℝ} {R : ℕ} (hC : 0 ≤ C) (hR : 0 < R)
    (h : ∀ r ≥ R, ∀ s : ℕ, r ≤ s → s ≤ 2*r → |f r - f s| ≤ C/r) :
    ∀ k r s : ℕ, R ≤ r → r ≤ s → s-r ≤ k → |f r - f s| ≤ 2*C/r := by
  intro k
  induction k with
  | zero =>
    intro r s _ _ _
    rw [show s = r by omega,sub_self,abs_zero]
    positivity
  | succ k ih =>
    intro r s hr hs hd
    by_cases hl : s ≤ 2*r
    · exact (h r hr s hs hl).trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
    have hr' : 0 < (r : ℝ) := by exact_mod_cast hR.trans_le hr
    have h₁ := h r hr (2*r) (by omega) le_rfl
    have h₂ := ih (2*r) s (by omega) (by omega) (by omega)
    apply ((abs_sub_le _ _ _).trans (add_le_add h₁ h₂)).trans_eq
    push_cast
    field_simp
    ring

theorem dyadic_limit {f : ℕ → ℝ} {C : ℝ} {R : ℕ} (hC : 0 ≤ C) (hR : 0 < R)
    (h : ∀ r ≥ R, ∀ s : ℕ, r ≤ s → s ≤ 2*r → |f r - f s| ≤ C/r) :
    Tendsto f atTop (𝓝 (limUnder atTop f)) ∧
      ∀ r ≥ R, |f r - limUnder atTop f| ≤ 2*C/r := by
  have hb (r s : ℕ) (hr : R ≤ r) (hs : r ≤ s) :=
    dyadic_bound hC hR h (s-r) r s hr hs le_rfl
  have hc : CauchySeq f := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨n,hn⟩ := exists_nat_gt (2*C / ε)
    let N := max R n
    have hR' : R ≤ N := le_max_left _ _
    have hn' := hn.trans_le (Nat.cast_le.mpr (show n ≤ N from le_max_right _ _))
    refine ⟨N,fun m hm => ?_⟩
    rw [Real.dist_eq,abs_sub_comm]
    apply (hb N m hR' hm).trans_lt
    rw [div_lt_iff₀ (by exact_mod_cast hR.trans_le hR'),mul_comm ε]
    exact (div_lt_iff₀ hε).mp hn'
  obtain ⟨L,hL⟩ := cauchySeq_tendsto_of_complete hc
  rw [hL.limUnder_eq]
  refine ⟨hL,fun r hr => ?_⟩
  exact le_of_tendsto (hL.const_sub (f r)).abs
    ((eventually_ge_atTop r).mono fun s hs => hb r s hr hs)

variable {V t : ℝ≥0} {A W C K : ℝ}

/-- Only the `p=2, M=2` localization estimate from (sr-loc) is needed here. -/
theorem cutCov_limit (hA : 0 < A) (hW : 0 < W) (hC : 0 ≤ C)
    (hg : MemLp (gain walk t 0) 2 (sampleLaw V t))
    (he : ∀ R : ℕ, W ≤ R → NormBound (sampleLaw V t)
      (gain walk t 0 - localGain t R (-(A*(R/W))) 0) 2 (C*A*(W/R)^2)) :
    Tendsto (cutCov V t) atTop (𝓝 (limitCov V t)) ∧
    ∀ R : ℕ, W ≤ R → |cutCov V t R - limitCov V t| ≤ 24*C*A*normalNorm V 4^2*W^2 / R := by
  let B := 12*C*A*normalNorm V 4^2*W^2
  have hB : 0 ≤ B := by unfold B; positivity
  have hr : 0 < ⌈W⌉₊ := Nat.ceil_pos.mpr hW
  have hb (r : ℕ) (hr' : ⌈W⌉₊ ≤ r) (s : ℕ) (hs : r ≤ s) (hu : s ≤ 2*r) :
      |cutCov V t r - cutCov V t s| ≤ B/r := by
    have hr'' : 0 < (r : ℝ) := by exact_mod_cast hr.trans_le hr'
    have hu' : (s : ℝ) ≤ 2*r := by exact_mod_cast hu
    apply (cutCov_compare hs hg (he r (Nat.ceil_le.mp hr'))).trans
    apply (mul_le_mul_of_nonneg_left (add_le_add_right hu' (r : ℝ)) (by positivity)).trans_eq
    unfold B
    field_simp
    ring
  obtain ⟨hl,ha⟩ := dyadic_limit hB hr hb
  refine ⟨hl,fun R hR => ?_⟩
  exact (ha R (Nat.ceil_le.mpr hR)).trans_eq (by unfold B; ring)

theorem cutCov_error {R : ℕ} (hA : 0 < A) (hW : 0 < W) (hC : 0 ≤ C)
    (hK : W ≤ K*A^2) (hR : W ≤ R)
    (hg : MemLp (gain walk t 0) 2 (sampleLaw V t))
    (he : ∀ r : ℕ, W ≤ r → NormBound (sampleLaw V t)
      (gain walk t 0 - localGain t r (-(A*(r/W))) 0) 2 (C*A*(W/r)^2)) :
    |cutCov V t R - limitCov V t| ≤ 24*C*K*normalNorm V 4^2*A^3*(W/R) := by
  apply ((cutCov_limit hA hW hC hg he).2 R hR).trans
  rw [sq W]
  apply le_trans _ (le_of_eq (show 24*C*A*normalNorm V 4^2*(K*A^2*W) / R =
    24*C*K*normalNorm V 4^2*A^3*(W/R) by ring))
  gcongr

end Response

end
end KPZ
