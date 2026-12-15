module

public import KPZ.Mixing.Expansion

@[expose] public section

namespace KPZ.Mixing

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Profiles Real

variable {σ : LineLaw} {φ : Line → ℝ} {C a b t : ℝ}

private theorem iterate (h : RegularLaw σ) (hm : MeanTest σ) (hl : LimitMixing σ)
    (hφ : Earlier a φ) (hc : MomentBound σ C) (hC : 0 < C) (ht : 0 < t) (θ : ℝ) (n : ℕ) :
    ‖characteristic σ (extend φ θ a (knot a t n)) - characteristic σ φ * factor σ θ (n*t)‖ ≤
      (5*|θ|^3*C^3*√t+(exponent σ θ)^2*t)*(n*t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let x := knot a t n
    have hx : a ≤ x := le_add_of_nonneg_right (by positivity)
    have he := local_factor h hm hl (hφ.extend θ hx) hc hC (show x < x+t by linarith) θ
    rw [extend_add,add_sub_cancel_left] at he
    rw [knot_next,Nat.cast_succ,add_mul,one_mul,factor_add]
    apply (norm_sub_le_norm_sub_add_norm_sub _
      (characteristic σ (extend φ θ a x) * factor σ θ t) _).trans
    have h₁ := mul_le_of_le_one_right (norm_nonneg
      (characteristic σ (extend φ θ a x) - characteristic σ φ * factor σ θ (n*t)))
      (factor_le h θ ht.le)
    rw [← mul_assoc (characteristic σ φ),← sub_mul,norm_mul]
    exact (add_le_add he (h₁.trans ih)).trans_eq (by ring)

private theorem error_limit {T B D : ℝ} :
    Tendsto (fun n : ℕ => (B*√(T/n)+D*(T/n))*T) atTop (𝓝 0) := by
  have hu := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop T
  simpa using ((hu.sqrt.const_mul B).add (hu.const_mul D)).mul_const T

/-- Factorization of a characteristic function at the latest increment. -/
theorem characteristic_extend (h : RegularLaw σ) (hm : MeanTest σ) (hl : LimitMixing σ)
    (hφ : Earlier a φ) (hab : a ≤ b) (θ : ℝ) :
    characteristic σ (extend φ θ a b) = characteristic σ φ * factor σ θ (b-a) := by
  rcases hab.eq_or_lt with rfl|hab
  · simp
  obtain ⟨C,hC,hc⟩ := hm.normalized h
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  refine le_antisymm ?_ (norm_nonneg _)
  apply ge_of_tendsto (error_limit (T := b-a) (B := 5*|θ|^3*C^3) (D := (exponent σ θ)^2))
  filter_upwards [eventually_gt_atTop 0] with n hn
  have he := iterate h hm hl hφ hc hC (div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hn)) θ n
  rw [knot_end a b hn,mul_div_cancel₀ _ (by positivity)] at he
  exact he

end
end KPZ.Mixing
