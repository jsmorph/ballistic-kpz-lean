module

public import KPZ.StripMoments.Comparison

@[expose] public section

namespace KPZ.Barrier.RealTime

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Set

variable {τ t : ℝ≥0} {n m L : ℕ} {R c e a p q r s : ℝ} {D B : Box}
  {Z : Zone} {ω ν : Sample n} {S U : Set ℤ}

private theorem root_error (hq : q < 1) {x A : ℝ}
    (hn : 1 ≤ (n:ℝ)) (h : A/(1-q)^2 ≤ (n:ℝ)) (M : ℕ)
    (hx : x^2 ≤ A*(1/(n:ℝ)^(2*M+1))) : x ≤ (1-q)/(n:ℝ)^M := by
  have h' := sub_pos.mpr hq
  have hn' := zero_lt_one.trans_le hn
  have hA' := (div_le_iff₀ (sq_pos_of_pos h')).mp h
  have hu : x^2 ≤ ((1-q)/(n:ℝ)^M)^2 := by
    apply hx.trans
    rw [mul_one_div,div_pow,pow_succ,mul_comm 2 M,pow_mul]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact (mul_le_mul_of_nonneg_right hA' (sq_nonneg _)).trans_eq (by ring)
  exact le_of_sq_le_sq hu (by positivity)

theorem compressed_error (hR : 0 ≤ R) (ha : 0 < a) (hq : q < 1) (M : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (n:ℝ)^(a*0.99) ≤ m →
      ∀ D : Box, D.card ≤ n^4 → D ⊆ region R n →
      ∀ τ : ℝ≥0, τ ≤ 1 → (n:ℝ) ≤ n*(τ:ℝ)+1 →
      ∀ (Z : Zone) (L : ℕ) (e c : ℝ), Z.domain = D →
        (grid 1 n).real {ω | ¬(Uniform Z L e c ω ∧ Local Z ω)} ≤ stripError n m D →
        (grid τ n).real {ω | ¬(Uniform Z L e c ω ∧ Local Z ω)} ≤ (1-q)/(n:ℝ)^M := by
  have hlim := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
    (exp (budget R)/(1-q)^2)
  filter_upwards [hlim,stripError_small ha zero_lt_one (2*M+1),eventually_ge_atTop 1]
    with n hlim hs hn m hm D hD hd τ hτ h Z L e c hz hg
  have hi := (hs m hm D hD).2
  rw [sub_zero,div_one,show (2:ℝ) = 1+1 by norm_num,add_div] at hi
  apply root_error hq (by exact_mod_cast hn) hlim
  exact (comparison hR hn hτ h (hz ▸ hd : Z.domain ⊆ region R n) L e c).trans
    (mul_le_mul_of_nonneg_left (hg.trans (by linarith)) (exp_pos _).le)

end

end KPZ.Barrier.RealTime
