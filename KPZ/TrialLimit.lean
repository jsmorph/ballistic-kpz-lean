module

public import KPZ.TrialBound
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

namespace KPZ

open Filter Topology
open scoped NNReal
noncomputable section

variable {r ε C v : ℝ}

theorem trial_allowance (hr : 0 ≤ r) (hr' : r < 1) (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ s : ℕ,
      ∑ j ∈ Finset.range s, η*((j:ℝ)+1)*s * r^j ≤ ε*s/4 := by
  have hs : Summable fun j : ℕ => ((j:ℝ)+1) * r^j := by
    simp_rw [add_mul,one_mul]
    simpa using (summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖r‖ < 1 by rwa [Real.norm_eq_abs,abs_of_nonneg hr])).add
        (summable_geometric_of_lt_one hr hr')
  let M := (∑' j : ℕ, ((j:ℝ)+1) * r^j) + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos (tsum_nonneg fun _ => by positivity) zero_lt_one
  let η := ε / 4 / M
  have hη : 0 < η := by unfold η; positivity
  refine ⟨η,hη,fun s => ?_⟩
  have hm : ∑ j ∈ Finset.range s, ((j:ℝ)+1)*r^j ≤ M :=
    le_trans (hs.sum_le_tsum _ (fun _ _ => by positivity)) (le_add_of_nonneg_right zero_le_one)
  calc
    _ = η*s * ∑ j ∈ Finset.range s, ((j:ℝ)+1)*r^j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ η*s * M := by gcongr
    _ = _ := by unfold η; field_simp

theorem trial_error (hr : 0 ≤ r) (hr' : r < 1) (he : 0 < ε) (B : ℝ) :
    ∀ᶠ s : ℕ in atTop,
      B*s^3 * (r^s + s*(6/(s:ℝ)^6)) < ε*s/4 := by
  have h₁ := tendsto_pow_const_mul_const_pow_of_lt_one 3 hr hr'
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  have h₂ := ht.const_div_atTop (6:ℝ)
  have h := (h₁.add h₂).const_mul B
  simp only [add_zero,mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (show 0 < ε/4 by positivity)),eventually_ge_atTop 1]
    with s hh hs
  have hpos : 0 < (s : ℝ) := by exact_mod_cast hs
  have hle : (1 : ℝ) ≤ s := by exact_mod_cast hs
  calc
    _ = B*((s:ℝ)^3*r^s + 6/s^2) := by field_simp
    _ < ε/4 := hh
    _ ≤ _ := by nlinarith

theorem trial_small (hr : 0 ≤ r) (hr' : r < 1) (he : 0 < ε)
    (hv : 0 ≤ v) (C : ℝ) (D : ℕ) :
    ∀ᶠ s : ℕ in atTop, ∀ n : ℕ, (n : ℝ) ≤ C*s^3 →
      ∀ τ : ℝ≥0, τ ≤ 1 →
        (v * (((D*s*s+n : ℕ) : ℝ)*τ) + ε*s) * (r^s + s*(6/(s:ℝ)^6)) < ε*s/4 := by
  filter_upwards [trial_error hr hr' he (v*(D+C)+ε),eventually_ge_atTop 1]
    with s h hs n hn τ hτ
  apply lt_of_le_of_lt _ h
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have h1 : (s:ℝ)^2 ≤ (s:ℝ)^3 := pow_le_pow_right₀ hs' (by decide)
  have h2 : (s:ℝ) ≤ (s:ℝ)^3 := le_self_pow₀ hs' (by decide)
  have h3 : ((D*s*s+n : ℕ):ℝ) * τ ≤ ((D:ℝ)+C)*s^3 := by
    apply le_trans (mul_le_of_le_one_right (by positivity) (NNReal.coe_le_coe.mpr hτ))
    push_cast
    linarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg D : (0:ℝ) ≤ D)]
  linarith [mul_le_mul_of_nonneg_left h3 hv,mul_le_mul_of_nonneg_left h2 he.le]

end
end KPZ
