module

public import KPZ.Superlinear.Wait

@[expose] public section

namespace KPZ.Superlinear

open MeasureTheory Filter Topology Real
open Fields Calibration Fields.Contact PressureBlocks PressureBlocks.Dyad
open scoped NNReal ENNReal
noncomputable section

variable {α p q x y ε K : ℝ} {i j : ℕ}

variable {δ c s : ℝ}

theorem times (k : ℕ) (hδ : 0 < δ) :
    ∃ u : ℝ, 0 < u ∧ ∀ᶠ i : ℕ in atTop, ∃ n : ℕ, u*2^i ≤ n ∧
      ((n+k*n+n:ℕ):ℝ) ≤ δ*2^i := by
  let u := δ/(2*((k:ℝ)+2))
  have hu : 0 < u := by unfold u; positivity
  refine ⟨u,hu,?_⟩
  filter_upwards [((tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ) < 2)).const_mul_atTop hu).eventually_ge_atTop 1]
    with i hi
  let n := ⌈u*2^i⌉₊
  have hn : (n:ℝ) ≤ 2*(u*2^i) := by
    change 1 ≤ u*2^i at hi
    linarith only [hi,show (n:ℝ) < u*2^i+1 from Nat.ceil_lt_add_one (by positivity)]
  refine ⟨n,Nat.le_ceil _,?_⟩
  push_cast
  calc
    _ = ((k:ℝ)+2)*n := by ring
    _ ≤ ((k:ℝ)+2)*(2*(u*2^i)) := mul_le_mul_of_nonneg_left hn (by positivity)
    _ = δ*2^i := by unfold u; field_simp

theorem small_time (A : Setup α) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ A.D*c^α ≤ ε := by
  have ht : ContinuousAt (fun x : ℝ => A.D*x^α) 0 :=
    continuousAt_const.mul (Real.continuous_rpow_const A.alpha.le).continuousAt
  have he : A.D*(0:ℝ)^α < ε := by rwa [zero_rpow A.alpha.ne',mul_zero]
  obtain ⟨c,hc,hc₁,h⟩ := ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from eventually_mem_nhdsWithin).and
    (((eventually_lt_nhds (by norm_num : (0:ℝ) < 1)).and
      (ht.tendsto.eventually (gt_mem_nhds he))).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨c,hc,hc₁.le,h.le⟩

theorem wait_bound (A : Setup α) (hs : 0 < s) (hc : c ≤ 1)
    (hb : A.D*c^α ≤ ε*s) (hδ : 0 < δ) :
    ∀ᶠ i : ℕ in atTop, ∀ j : ℕ, δ*2^i ≤ (j:ℝ) → j ≤ c*2^i →
      ∀ x : ℤ, 1-ε ≤ (clocks j).real (offer j x x (s*amplitude α i)) := by
  have hsp := speed_pos
  filter_upwards [(price_limit A.half).eventually_le_const
    (show 0 < speed*δ/s by positivity)] with i hi j hj hj' x
  have ha := amplitude_pos α i
  have hj₀ : 0 < j := by exact_mod_cast (show (0:ℝ)<δ*2^i by positivity).trans_le hj
  have hj₁ : j ≤ duration i := by
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [cast_duration]
    exact hj'.trans (mul_le_of_le_one_left (by positivity) hc)
  apply wait_offer (by positivity) (by positivity)
  · rw [NNReal.coe_natCast]
    apply le_trans _ (mul_le_mul_of_nonneg_left hj hsp.le)
    rw [← mul_assoc,← div_le_iff₀ (by positivity),mul_div_assoc,← price,mul_comm]
    exact (le_div_iff₀ hs).mp hi
  have hu := A.bound i j hj₀ hj₁ 0 (by
    rw [Int.cast_zero,abs_zero]
    have := A.rho
    have := angle_pos α i
    positivity)
  apply hu.trans
  have hv := rpow_le_rpow (by positivity) ((div_le_iff₀ (by positivity)).mpr hj') A.alpha.le
  have := A.D_pos
  apply (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ A.D*amplitude α i)).trans
  rw [mul_right_comm,← mul_assoc ε]
  exact mul_le_mul_of_nonneg_right hb ha.le

end
end KPZ.Superlinear
