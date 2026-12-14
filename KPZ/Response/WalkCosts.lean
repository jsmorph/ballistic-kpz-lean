module

public import KPZ.Response.WalkTails
public import KPZ.Response.Localization

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Calibration

def WalkCosts (n : ℕ) (c u : ℝ) (x : Heights) : Prop :=
  ∀ i : ℤ, |walk i x| ≤ u*beta n + costSlope n (c/4) * |(i:ℝ)|

theorem walkCosts_measurable (n : ℕ) (c u : ℝ) :
    MeasurableSet {x | WalkCosts n c u x} := by
  simp only [WalkCosts,Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_le
    (show Measurable (fun x => |walk i x|) by fun_prop) measurable_const

variable {K c u : ℝ} {n : ℕ} {x : Heights}

private def level (K c u : ℝ) (j : ℕ) :=
  (u + c/4*j) / √(10*K*((j:ℝ)+1))

private theorem level_le (hK : 0 < K) (hc : 0 < c) (hu : 0 < u) (hn : 1 ≤ n)
    (hw : spatialWidth n ≤ K * beta n^2) (j : ℕ) :
    level K c u j * √(shell n j:ℝ) ≤ (u + c/4*j)*beta n := by
  have ha := beta_pos (n:ℝ≥0)
  have hs := shell_size (t := n) (by exact_mod_cast hn) j
  have he : √(shell n j:ℝ) ≤ √(10*K*((j:ℝ)+1))*beta n := by
    rw [sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [mul_pow,sq_sqrt (by positivity)]
    apply hs.trans
    exact (mul_le_mul_of_nonneg_left hw (by positivity)).trans_eq (by ring)
  apply (mul_le_mul_of_nonneg_left he (by unfold level; positivity : 0 ≤ level K c u j)).trans_eq
  rw [level,← mul_assoc,div_mul_cancel₀ _ (by positivity)]

private theorem WalkCosts.of_shells (hK : 0 < K) (hc : 0 < c) (hu : 0 < u) (hn : 1 ≤ n)
    (hw : spatialWidth n ≤ K * beta n^2)
    (he : ∀ j : ℕ, x ∉ largeWalk (shell n j) (level K c u j)) :
    WalkCosts n c u x := by
  intro i
  have hn' : 0 < (n:ℝ≥0) := by positivity
  obtain ⟨j,hj,hi⟩ := exists_shell hn' i
  have h₁ : |walk i x| ≤ level K c u j * √(shell n j:ℝ) := by
    exact le_of_not_gt fun h => he j ⟨i,by rwa [mem_window,sub_zero],h⟩
  apply (h₁.trans (level_le hK hc hu hn hw j)).trans
  rw [add_mul]
  exact add_le_add le_rfl (slope_shell hn' (by positivity) hj)

variable {μ : Measure Heights} [IsProbabilityMeasure μ]

theorem Diffusive.walk_cost_tails (h : Diffusive μ)
    (ht : ∀ i, MeasurePreserving (translate i) μ μ)
    (hw : WidthUpper) (hc : 0 < c) (hc' : c ≤ 1) {m : ℕ} (hm : 24 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ u : ℝ, 1 ≤ u →
      μ.real {x | ¬WalkCosts n c u x} ≤ C / u^m := by
  obtain ⟨K,hK,hk⟩ := hw
  obtain ⟨L,hL,hl⟩ := h.maximal ht (by omega : 24 ≤ 2*(m+2))
  let C := L * (10*K)^(m+2)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C / (c/4)^((m+2)+2) * shellSum, mul_pos (by positivity) shellSum_pos,?_⟩
  filter_upwards [hk,eventually_ge_atTop 1] with n hn hn'
  intro u hu
  have hu' := zero_lt_one.trans_le hu
  let E := fun j => largeWalk (shell n j) (level K c u j)
  have hs : {x | ¬WalkCosts n c u x} ⊆ ⋃ j : ℕ, E j := by
    intro x hx
    by_contra he
    exact hx (WalkCosts.of_shells hK hc hu' hn' hn (fun j h' =>
      he (Set.mem_iUnion.mpr ⟨j,h'⟩)))
  apply (measureReal_mono hs).trans
  apply shell_bound (r := m+2) hu (by positivity : 0 < c/4) (by linarith) hC.le
  intro j
  have hr : 0 < shell n j := Nat.mul_pos (by omega) (cellSize_pos (by positivity))
  apply (hl _ hr (level K c u j) (by unfold level; positivity)).trans_eq
  unfold level C
  rw [div_pow,div_div_eq_mul_div,pow_mul (√_ : ℝ),sq_sqrt (by positivity),
    show m+(m+2)+2 = 2*(m+2) by omega,mul_pow (10*K)]
  ring

end Response

end
end KPZ
